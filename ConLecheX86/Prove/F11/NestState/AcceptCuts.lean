import ConLecheX86.Prove.F11.NestState.AcceptBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc nsOut NfsChain GrpRO)

variable (T : TierI) [XHost]

/-! ## The GRP record, opened -/

/-! ## The KEY the text builds on its stack -/

/-- **The KEY view introduced**: the three words read-only with the key's facts and its `ds` list. -/
theorem keyRO_intro {A dsp : BitVec 64} {kw : List (BitVec 64)} {k : NestKey}
    (h1 : kw.length = 3) (h2 : (lo32 kw 0).toNat = k.cname) (h3 : (hi32 kw 0).toNat = k.lvls)
    (h4 : (lo32 kw 2).toNat = k.ds.length) (h5 : RdOK A 24) (h6 : kw.getD 1 0#64 = dsp) :
    (A ↦₆₄ᵣ* kw) ∗ HsRO dsp k.ds ⊢ KeyRO A k := by
  refine Entails.sepExists_right kw (entails_trans (pure_intro (show kw.length = 3 ∧
    (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧ (lo32 kw 2).toNat = k.ds.length ∧
    RdOK A 24 from ⟨h1, h2, h3, h4, h5⟩)) ?_)
  rw [h6]
  exact Entails.refl _

/-! ## The state at a round of the loop -/

/-- The state after the first `i` entries of the group: the keys the model's fold has gathered, the active
chain and the constructors' records as they were. -/
@[reducible] def nsAt (a : AGArgs) (i : Nat) : NestState :=
  { a.ns with keys := keysAt a.k.lvls a.k.ds a.grp a.ns.keys i }

/-! ## The cuts -/

/-! ## The stack frame: 72 bytes -/

/-! ## Opening the precondition -/

theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end ConLecheX86.Prove.F11.NestSt.Accept
