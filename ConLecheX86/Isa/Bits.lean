module

public import X86WP.Rules.Div
public import X86WP.Tactic
public meta import X86WP.Attr
public import X86WP.Attr
import Kraken.X64.Parser

open Kraken.X64

@[expose] public section

namespace X86WP

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-- `lzcnt src, dst` (Kraken's text): `dst` gets the number of leading zero bits of the source (`w.bits` for
zero); `cf` is whether the source is zero, `zf` whether the result is zero; every other flag undefined. -/
@[xrule] theorem wpS_lzcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) a.clz s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E
      { s' with status := { st with cf := (a == 0), zf := (a.clz == 0) } } M') :
    wpS (.instr (.regular asz w (.lzcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  exact WrM.setReg hw hm { st with cf := (a == 0), zf := (a.clz == 0) }
    (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => Or.inl ⟨rfl, h st m' hm'⟩)

/-- `tzcnt src, dst` (Kraken's text): `dst` gets the number of trailing zero bits of the source (`w.bits` for
zero); `cf` is whether the source is zero, `zf` whether the result is zero; every other flag undefined. -/
@[xrule] theorem wpS_tzcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) a.ctz s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E
      { s' with status := { st with cf := (a == 0), zf := (a.ctz == 0) } } M') :
    wpS (.instr (.regular asz w (.tzcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  exact WrM.setReg hw hm { st with cf := (a == 0), zf := (a.ctz == 0) }
    (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => Or.inl ⟨rfl, h st m' hm'⟩)

/-- `popcnt src, dst` (Kraken's text): `dst` gets the number of set bits of the source; `zf` is whether the
source is zero; `cf pf af sf of` are cleared. -/
@[xrule] theorem wpS_popcnt {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) a.cpop s' M')
    (h : wpS rest Q E
      { s' with status := { cf := false, pf := false, af := false, zf := (a == 0), sf := false,
                            of := false } } M') :
    wpS (.instr (.regular asz w (.popcnt dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  exact WrM.setReg hw hm
    { cf := false, pf := false, af := false, zf := (a == 0), sf := false, of := false }
    (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m' hm' => Or.inl ⟨rfl, h m' hm'⟩)

@[xrule] theorem wpS_bsr_nz {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a) (hnz : a ≠ 0)
    (hw : WrM asz s M (.reg dst) (BitVec.ofNat w.bits (w.bits - 1) - a.clz) s' M')
    (h : ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with zf := false } } M') :
    wpS (.instr (.regular asz w (.bsr dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  intro st
  have hz : (a == 0) = false := by rw [beq_eq_false_iff_ne]; exact hnz
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  exact WrM.setReg hw hm { st with zf := false } (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _
    (fun m' hm' => Or.inl ⟨rfl, h st m' hm'⟩)

end X86WP

namespace DraftSide.Isa.BitsSmoke

open Kraken.X64.Parser
open X86WP

variable [XHost]

end DraftSide.Isa.BitsSmoke
