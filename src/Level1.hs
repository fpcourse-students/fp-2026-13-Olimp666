-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam name body -> do
    arg <- fresh
    res <- fresh
    bodyEqs <- equations (Env (Map.insert name arg types)) body res
    pure ((expected, arg :-> res) : bodyEqs)
  App function argument -> do
    argTy <- fresh
    funEqs <- equations env function (argTy :-> expected)
    argEqs <- equations env argument argTy
    pure (funEqs ++ argEqs)
  If condition consequent alternative -> do
    condEqs <- equations env condition TBool
    thenEqs <- equations env consequent expected
    elseEqs <- equations env alternative expected
    pure (condEqs ++ thenEqs ++ elseEqs)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify left right = case (left, right) of
  (TVar name, ty)
    | ty == TVar name -> pure mempty
    | name `Set.member` freeTVars ty ->
        throwError ("Возникает циклическое ограничение: " <> name <> " встречается в " <> show ty)
    | otherwise -> pure (substTyOf [(name, ty)])
  (ty, TVar name) ->
    unify (TVar name) ty
  (TInt, TInt) -> pure mempty
  (TBool, TBool) -> pure mempty
  (lhs1 :-> rhs1, lhs2 :-> rhs2) -> do
    s1 <- unify lhs1 lhs2
    s2 <- unify (s1 `appSubstTy` rhs1) (s1 `appSubstTy` rhs2)
    pure (s2 <> s1)
  _ -> throwError ("Несовместимые типы: " <> show left <> " и " <> show right)


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve = go mempty
  where
    go subst [] = pure subst
    go subst ((left, right) : rest) = do
      let left' = subst `appSubstTy` left
          right' = subst `appSubstTy` right
      s <- unify left' right'
      go (s <> subst) rest


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  res <- fresh
  eqs <- equations (Env Map.empty) term res
  subst <- solve eqs
  pure (subst `appSubstTy` res)
