-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
||| Div/mod lemma library for ABI alignment proofs.
|||
||| Consolidates the number-theoretic lemmas used by ABI layout modules across
||| the hyperpolymath estate (absolute-zero, civic-connect, and any future
||| Idris2 ABI consumers), so each repo imports them rather than re-postulating.
|||
||| Every lemma here is proved. None uses an escape hatch.
|||
||| The lemmas are stated for `divN` and `modN`, defined below, not for the
||| Prelude `div` and `mod`. In Idris2 0.8.0 `Data.Nat` exports `divNat` and
||| `modNat` opaquely (`export partial`), so `div` and `mod` on Nat do not
||| reduce outside that module; even `7 mod 3 = 1` does not check by `Refl`.
||| `divN` and `modN` use the public, total `divNatNZ` and `modNatNZ`. Only
||| `base` is needed: `contrib` has a division theorem, but is not always there.
|||
||| @see https://github.com/hyperpolymath/absolute-zero/issues/27

module AbsoluteZero.ABI.Proofs.DivMod

import Data.So
import Data.Nat
import Control.Relation

%default total

export infixl 9 `divN`, `modN`

||| Quotient on Nat; 0 when the divisor is 0 (the lemmas exclude that case).
public export
divN : Nat -> Nat -> Nat
divN _ Z = 0
divN n (S d) = divNatNZ n (S d) ItIsSucc

||| Remainder on Nat; the dividend itself when the divisor is 0.
public export
modN : Nat -> Nat -> Nat
modN n Z = n
modN n (S d) = modNatNZ n (S d) ItIsSucc

--------------------------------------------------------------------------------
-- Aligned size
--------------------------------------------------------------------------------

||| Pad `size` by what is missing, given its remainder.
public export
padBy : (size, align, remainder : Nat) -> Nat
padBy size align Z = size
padBy size align r@(S _) = size + (align `minus` r)

||| Round `size` up to the next multiple of `align`.
||| If `size` is already aligned, returns `size` unchanged.
public export
alignedSize : (size : Nat) -> (align : Nat) -> Nat
alignedSize size align = padBy size align (size `modN` align)

--------------------------------------------------------------------------------
-- Supporting lemmas (divisor written as `S d`)
--------------------------------------------------------------------------------

quot : Nat -> Nat -> Nat
quot n d = divNatNZ n (S d) ItIsSucc

rem : Nat -> Nat -> Nat
rem n d = modNatNZ n (S d) ItIsSucc

||| `lte` decides the order, in the form the definitions of `div'` and `mod'`
||| branch on.
split : (a, b : Nat) -> Either (lte a b = True, LTE a b) (lte a b = False, LT b a)
split Z _ = Left (Refl, LTEZero)
split (S _) Z = Right (Refl, LTESucc LTEZero)
split (S a) (S b) = case split a b of
  Left (e, p) => Left (e, LTESucc p)
  Right (e, p) => Right (e, LTESucc p)

minusBelow : (n, d : Nat) -> LTE (minus n d) n
minusBelow Z _ = LTEZero
minusBelow (S n) Z = reflexive
minusBelow (S n) (S d) = lteSuccRight (minusBelow n d)

||| Fuel that covers `n` still covers `n` after one subtraction.
fuelStep : (n, d, fuel : Nat) -> LTE n (S fuel) -> LTE (minus n (S d)) fuel
fuelStep Z _ _ _ = LTEZero
fuelStep (S n) d fuel (LTESucc p) = transitive (minusBelow n d) p

remBound : (fuel, n, d : Nat) -> LTE n fuel -> LTE (mod' fuel n d) d
remBound Z Z _ _ = LTEZero
remBound (S fuel) n d p = case split n d of
  Left (e, q) => rewrite e in q
  Right (e, _) => rewrite e in remBound fuel (minus n (S d)) d (fuelStep n d fuel p)

identFuel : (fuel, n, d : Nat) -> LTE n fuel -> n = div' fuel n d * S d + mod' fuel n d
identFuel Z Z _ _ = Refl
identFuel (S fuel) n d p = case split n d of
  Left (e, _) => rewrite e in Refl
  Right (e, q) => rewrite e in
    trans (sym (plusMinusLte (S d) n q)) $
    trans (plusCommutative _ _) $
    trans (cong (S d +) (identFuel fuel (minus n (S d)) d (fuelStep n d fuel p))) $
    plusAssociative (S d) _ _

ident : (n, d : Nat) -> n = quot n d * S d + rem n d
ident n d = identFuel n n d reflexive

remLT : (n, d : Nat) -> LT (rem n d) (S d)
remLT n d = LTESucc (remBound n n d reflexive)

tooBig : (d, x, y, r : Nat) -> LT r (S d) -> r = (S d + x) + y -> Void
tooBig d x y r lt e = succNotLTEpred $
  transitive lt (rewrite e in transitive (lteAddRight (S d)) (lteAddRight (S d + x)))

||| Two decompositions with remainders below the divisor share the remainder.
sameRem : (d, q1, q2, r1, r2 : Nat) -> LT r1 (S d) -> LT r2 (S d) ->
  q1 * S d + r1 = q2 * S d + r2 -> r1 = r2
sameRem _ Z Z _ _ _ _ e = e
sameRem d Z (S q) r1 r2 lt _ e = void (tooBig d (q * S d) r2 r1 lt e)
sameRem d (S q) Z r1 r2 _ lt e = void (tooBig d (q * S d) r1 r2 lt (sym e))
sameRem d (S q1) (S q2) r1 r2 l1 l2 e = sameRem d q1 q2 r1 r2 l1 l2 $
  plusLeftCancel (S d) _ _ $
  trans (plusAssociative (S d) (q1 * S d) r1) $
  trans e $
  sym (plusAssociative (S d) (q2 * S d) r2)

remUnique : (n, d, q, r : Nat) -> LT r (S d) -> n = q * S d + r -> rem n d = r
remUnique n d q r lt prf = sameRem d (quot n d) q (rem n d) r (remLT n d) lt (trans (sym (ident n d)) prf)

swapMid : (a, b, c, e : Nat) -> (a + b) + (c + e) = (a + c) + (b + e)
swapMid a b c e =
  rewrite sym (plusAssociative a b (c + e)) in
  rewrite plusAssociative b c e in
  rewrite plusCommutative b c in
  rewrite sym (plusAssociative c b e) in
  plusAssociative a c (b + e)

addSplit : (a, b, d : Nat) ->
  a + b = ((quot a d + quot b d) + quot (rem a d + rem b d) d) * S d + rem (rem a d + rem b d) d
addSplit a b d =
  trans (cong2 (+) (ident a d) (ident b d)) $
  trans (swapMid (quot a d * S d) (rem a d) (quot b d * S d) (rem b d)) $
  trans (cong ((quot a d * S d + quot b d * S d) +) (ident (rem a d + rem b d) d)) $
  trans (plusAssociative _ _ _) $
  cong (+ rem (rem a d + rem b d) d) $
  trans (cong (+ quot (rem a d + rem b d) d * S d) (sym (multDistributesOverPlusLeft (quot a d) (quot b d) (S d))))
        (sym (multDistributesOverPlusLeft (quot a d + quot b d) (quot (rem a d + rem b d) d) (S d)))

multZero : (k, d : Nat) -> rem (k * S d) d = 0
multZero k d = remUnique (k * S d) d k 0 (LTESucc LTEZero) (sym (plusZeroRightNeutral _))

isZero : {n : Nat} -> n = 0 -> So (n == 0)
isZero Refl = Oh

roundUp : (size, d, r : Nat) -> rem size d = r -> LTE r (S d) -> size + minus (S d) r = S (quot size d) * S d
roundUp size d r e lte =
  trans (cong (+ minus (S d) r) (ident size d)) $
  trans (cong (\x => (quot size d * S d + x) + minus (S d) r) e) $
  trans (sym (plusAssociative _ _ _)) $
  trans (cong (quot size d * S d +) (trans (plusCommutative _ _) (plusMinusLte r (S d) lte)))
        (plusCommutative _ _)

aligned : (size, d, r : Nat) -> rem size d = r -> LTE r (S d) ->
  So (rem (padBy size (S d) r) d == 0)
aligned size d Z e _ = isZero e
aligned size d (S r) e lte = isZero $ trans (cong (\x => rem x d) (roundUp size d (S r) e lte)) (multZero (S (quot size d)) d)

--------------------------------------------------------------------------------
-- Lemma surface
--------------------------------------------------------------------------------

||| `alignedSize size align` is always a multiple of `align`.
export
alignedSizeCorrect :
  (size : Nat) -> (align : Nat) ->
  {auto 0 nonZero : So (align /= 0)} ->
  So (alignedSize size align `modN` align == 0)
alignedSizeCorrect _ Z = void (absurd nonZero)
alignedSizeCorrect size (S d) = aligned size d (rem size d) Refl (lteSuccLeft (remLT size d))

||| Euclidean division identity: every Nat is q*d + r.
export
divModIdentity :
  (n : Nat) -> (d : Nat) ->
  {auto 0 nonZero : So (d /= 0)} ->
  n = (n `divN` d) * d + (n `modN` d)
divModIdentity _ Z = void (absurd nonZero)
divModIdentity n (S d) = ident n d

||| Any multiple of `d` leaves remainder 0.
export
multModZero :
  (k : Nat) -> (d : Nat) ->
  {auto 0 nonZero : So (d /= 0)} ->
  So ((k * d) `modN` d == 0)
multModZero _ Z = void (absurd nonZero)
multModZero k (S d) = isZero (multZero k d)

||| The remainder of a sum depends only on the remainders of its parts.
export
addModDistrib :
  (a : Nat) -> (b : Nat) -> (d : Nat) ->
  {auto 0 nonZero : So (d /= 0)} ->
  (a + b) `modN` d = ((a `modN` d) + (b `modN` d)) `modN` d
addModDistrib _ _ Z = void (absurd nonZero)
addModDistrib a b (S d) = remUnique (a + b) d ((quot a d + quot b d) + quot (rem a d + rem b d) d)
  (rem (rem a d + rem b d) d) (remLT (rem a d + rem b d) d) (addSplit a b d)

