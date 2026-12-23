import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmsX141

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.Prove.F9.Decl.Kind

open ConLecheX86.Prove.F9.ArmX (kindXC withTbl withTbl_pre)

variable [XHost] (I : Iface)

/-- The posts of two kind contracts with the table agree on two states with the same stack pointer. -/
theorem post_eqX {tg tg' : Option Nat} {x : KArgs I} {s t : MachineData} (h : s.regs.rsp = t.regs.rsp) :
    (kindXC I tg).post x s.noMem = (kindXC I tg').post x t.noMem := by
  funext v
  show (kindC I tg).post x s.noMem v ∗ ConLecheX86.Prove.F9.PinsC.TblX x =
    (kindC I tg').post x t.noMem v ∗ ConLecheX86.Prove.F9.PinsC.TblX x
  rw [post_eq I h]

omit [XHost] in
/-- The memory at a give-up end with the table in the frame: everything but the caller's frame is any heap. -/
theorem end_memX {A B C X R : SepProp} {m : DataMem} (h : m ⊨ A ∗ B ∗ (C ∗ (X ∗ R))) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc C X R] at h
  exact end_mem h

/-- `decl_kind`'s cut table with the table lent: `cuts` with `NatOpTblCells ∗ R` as the frame and `kindXC`'s
args and access fact. -/
def cutsX (d : Nat) (x : KArgs I) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "decl_kind"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (kindXC I none).args x s ∧ (kindXC I none).acc x s ∧ Kraken.X64.Stack.EntryAligned s ∧ StackOK d s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
        ((Cells I x.S x.B x.d x.σ x.g ∗ StackCells x.lo s.noMem) ∗
          (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ R)))
  meas
    | .entry => fun _ => 2 ^ 64

set_option maxHeartbeats 2000000 in
theorem r_entryX {k : Nat} (hk : XInfixAt code k) {d : Nat} (hd : d ≤ 2 ^ 64) (ha : ArmsX I d)
    (x : KArgs I) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsX I d x R ra t).Region ((kindXC I none).Outcome d x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, hat, hlive, hlo, hroom⟩, -⟩, hacc, hal,
    hstk⟩ := hpre
  have hw : 4 * x.k < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hshape; omega
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.k)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db := by
    rw [hdi, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  obtain ⟨-, hwS, hwD, -⟩ := hacc.1.1
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 1080 8 (by omega))
  have hrb : X86WP.RdOK (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db) 1 := by
    rw [← hea]; exact X86WP.RdOK.of_wr (hwD.sub _ 1 (by omega))
  have htag := I.tag_byte x.d x.k x.r hat
  have hsplit := cells_split I x.S x.B x.d x.σ x.g (4 * x.k) hw _ hea
  rw [hsplit, ← h14]
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  xrun hk
  all_goals first
    | (rename_i hb
       refine exit_tail (c := kindXC I (some _)) (x := x) (R := R) (ra := ra)
         (by first | exact ha.thm | exact ha.defn | exact ha.ind | exact ha.ax | exact ha.opq | exact ha.quot) hd
         (fun m hm => ?_) hal hdf ⟨⟨h14, h15, hdi, hkn, hk32, hshape, hat, hlive, hlo, hroom⟩, ?_⟩ hacc hstk
         (fun m st _ h => Or.inl (outcome_tail h hsp hsaved hkept (post_eqX I hsp) (fun _ _ => trivial)
           (ends_tail h14' h15' hkept)))
       · rw [withTbl_pre]
         rw [h14, ← hsplit] at hm
         exact hm
       · rintro b ⟨⟩
         exact htag.symm.trans (tag_of_byte (by decide) hb))
    | skip
  xend
  exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, end_memX hm⟩

/-- **`decl_kind` meets `kindXC I none`** (its contract with `nat_op_tbl` lent to it) on every host that holds its
code (at any placement `k`) and whose six arms meet their contracts with the table (`ArmsX I d`), for every view
`I`, every reservation `d` the arms take. -/
theorem declKindX_meets_code {k : Nat} (hk : XInfixAt code k) {d : Nat} (hd : d ≤ 2 ^ 64) (ha : ArmsX I d) :
    (kindXC I none).Meets d (Kraken.Labels.label! "decl_kind") := by
  intro x R ra t hcall hargs hacc hstk
  rw [withTbl_pre] at hcall
  have hmem := sysv_call_heap hd hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsX I d x R ra t).runs_label (fun | .entry => r_entryX I hk hd ha x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk⟩ hmem

theorem declKindX_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9Decl2.fn.decl_kind k) {d : Nat}
    (hd : d ≤ 2 ^ 64) (ha : ArmsX I d) : (kindXC I none).Meets d (Kraken.Labels.label! "decl_kind") :=
  declKindX_meets_code I (code_eq_text ▸ hk) hd ha

end ConLecheX86.Prove.F9.Decl.Kind
