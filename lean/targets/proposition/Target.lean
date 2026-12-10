import Mathlib

structure FernandesFiniteGroup where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

instance FernandesFiniteGroup.instGroupCarrier (G : FernandesFiniteGroup) :
    Group G.carrier := G.group

instance FernandesFiniteGroup.instFiniteCarrier (G : FernandesFiniteGroup) :
    Finite G.carrier := G.finite

def fernandesGroupIso (G H : FernandesFiniteGroup) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

def fernandesSimultaneousPowerEquiv (G H : FernandesFiniteGroup) : Prop :=
  ∃ f : G.carrier ≃ H.carrier, ∀ (g : G.carrier) (n : ℤ), f (g ^ n) = (f g) ^ n

def fernandesStrictRefines (r s : FernandesFiniteGroup → FernandesFiniteGroup → Prop) :
    Prop :=
  (∀ G H, r G H → s G H) ∧ ∃ G H, s G H ∧ ¬ r G H

def wishpool_target_prop : Prop :=
  ∃ r : FernandesFiniteGroup → FernandesFiniteGroup → Prop,
    Equivalence r ∧
      fernandesStrictRefines fernandesGroupIso r ∧
      fernandesStrictRefines r fernandesSimultaneousPowerEquiv
