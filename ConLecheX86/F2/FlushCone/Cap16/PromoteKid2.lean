import ConLecheX86.F2.FlushCone.Cap16.PartPromoteKid2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Mech.CallRoom

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.PartKid
open_if_ns ConLecheX86.Prove.Cap16.PartKid ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open ConLecheX86.F2.Prove.Cap16.Kid (infix_b0 infix_b1)

variable [XHost]

/-- **The high half of `PromotedW`**: at or above the scratch base the low implication is vacuous, so
`cap_promote_go`'s `Promoted` IS `cap_promote_kid`'s `PromotedW`. -/
theorem promotedW_of_promoted {src st st' : Store} {sb h h' : Handle} (hge : sb ≤ h)
    (hp : Promoted src st st' sb h h') : PromotedW src st st' sb h h' :=
  ⟨fun hlow => absurd hge (Nat.not_le.mpr hlow), fun _ => hp⟩

/-- **The memory at the `retq` of `cap_promote_kid__keep`**, in the form `sysv_ret_mem` takes: the return
cell as an owned region, the empty reservation, and `kidC`'s own cells with the frame. The `S_SCR_BASE` cell
goes back into the middle of `GoArgs.cells`; the scratch words stay its last factor. -/
theorem ret_ent {V : Tables2} (x : GoArgs V) {B S r ra : BitVec 64} {R : SepProp} :
    ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ (r ↦₆₄ ra) ∗
      ((StoreCells2 B S x.img ∗ V.cells S x.vi ∗ LitCell S x.lr ∗
        ConLecheX86.Prove.F7.LimitCell S x.lim ∗
        memRegion x.lo (r.toNat - x.lo.toNat) ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit x.sus) ∗ R) ⊢
      memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗ (x.cells B S x.img x.vi r ∗ R) := by
  rw [memRegion_zero, SepProp.emp_sepConj]
  rw [show ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ (r ↦₆₄ ra) ∗
      ((StoreCells2 B S x.img ∗ V.cells S x.vi ∗ LitCell S x.lr ∗
        ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit x.sus) ∗ R)
      = (r ↦₆₄ ra) ∗ (x.cells B S x.img x.vi r ∗ R) from by
    simp only [GoArgs.cells, O_SCR_BASE]
    ac_rfl]
  exact SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)

/-- **The memory at the tail jump**, in the form `wpS_jmpR'` takes with the room `0`: the return cell, the
empty room, `goBelow`'s `pre` (which IS `kidBelow`'s: both are `goC.pre`) and the frame. -/
theorem jmp_ent {V : Tables2} (x : GoArgs V) {B S r ra : BitVec 64} {R : SepProp} :
    ((S + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗ (r ↦₆₄ ra) ∗
      ((StoreCells2 B S x.img ∗ V.cells S x.vi ∗ LitCell S x.lr ∗
        ConLecheX86.Prove.F7.LimitCell S x.lim ∗
        memRegion x.lo (r.toNat - x.lo.toNat) ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit x.sus) ∗ R) ⊢
      (r ↦₆₄ ra) ∗ (memRegion (r - BitVec.ofNat 64 0) 0 ∗ (x.cells B S x.img x.vi r ∗ R)) := by
  rw [memRegion_zero, SepProp.emp_sepConj]
  exact X86WP.Heap.Entails.of_eq (by simp only [GoArgs.cells, O_SCR_BASE]; ac_rfl)

/-- **`goC`'s promise entails `kidC`'s, at or above the scratch base.** The two posts differ in ONE
conjunct of the pure part -- `Promoted` against `PromotedW`, its first -- so the rest of the conjunction is
handed over whole. -/
theorem post_go_to_kid {V : Tables2} {x : GoArgs V} {t s : MachineData}
    (hge : x.sb ≤ t.regs.rdi.toBitVec.toNat) :
    (goC V).post x t s ⊢ (kidC V).post x t s := by
  intro h hp
  obtain ⟨st', img', vi', sus', h₁, h₂, hd, hu, ⟨he, hpr, hrest⟩, hc⟩ := hp
  exact ⟨st', img', vi', sus', h₁, h₂, hd, hu, ⟨he, promotedW_of_promoted hge hpr, hrest⟩, hc⟩

theorem kid_meets_of_go (V : Tables2) (n : Nat) {k : Nat} (hk : XInfixAt Kid.code k)
    (hgo : (goBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_go")) :
    (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  have hal8 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  obtain ⟨hargsK, hlt⟩ := hargs
  obtain ⟨himg, hvok, hwf, hsb32, hlr, hscr, hsag, hlim, hrdi32, hnode, hfit, hpads, hma0⟩ := hargsK
  obtain ⟨hsacc, hvacc, harea, hscacc⟩ := hacc
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        V.cells t.regs.r14.toBitVec x.vi ∗
        ((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
        LitCell t.regs.r14.toBitVec x.lr ∗
        ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus) ∗ R) := hmem
  have hmem2 : t.dmem ⊨ ((t.regs.r14.toBitVec + 2048#64) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        V.cells t.regs.r14.toBitVec x.vi ∗
        LitCell t.regs.r14.toBitVec x.lr ∗
        ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.img.limit x.sus) ∗ R) := by
    exact SepProp.Satisfies.mono X86WP.Heap.Entails.of_eq hmem'
  have hrd : RdOK (t.regs.r14.toBitVec + 2048#64) 8 := by
    refine RdOK.within_wr hsacc.1 ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_ofNat]
    lia
  rw [label_addr hk (j := 0) (by rfl)]
  refine runs_of_wpS_cont (s := t) (infix_b0 hk) hmem2 ?_
  xstep 3
  case ht =>
    rename_i hlow
    have hlow' : t.regs.rdi.toBitVec.toNat < x.sb := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.sb < 2 ^ 64 by lia)] at hlow
      exact hlow
    intro m hm
    rw [label_addr hk (j := Code.b_cap_promote_kid.length) (by rfl)]
    refine runs_of_wpS_cont (infix_b1 hk) hm ?_
    xstep
    case' hrok =>
      show RdOK t.regs.rsp.toBitVec 8
      simpa using hstk.1
    intro m' hm'
    refine Runs.done (Or.inl ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩,
      ⟨rfl, rfl, rfl, rfl⟩, hrdi32⟩)
    have hphi : PromotedW x.src x.st x.st x.sb t.regs.rdi.toBitVec.toNat t.regs.rdi.toBitVec.toNat ∧
        StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ V.acc t.regs.r14.toBitVec x.vi ∧
        Grow2 x.img x.img ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.old ∧
        SrcAgree x.src x.st x.sb ∧ x.st.decl = x.st.decl ∧
        (∀ (h : Handle) (v : NodeN), x.st.node? h = some (.n v) → x.st.node? h = none →
          ConLecheX86.F2.Prove.Env.nw x.img.us h = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 x.st x.img.us x.st.top ∧
        ConLecheX86.Model.Store.PadsOK2 x.st x.img.us ∧ Moved.Marks x.src x.st x.img.limit x.sb x.old x.sus ∧
        Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus x.sus :=
      ⟨PromotedW.of_low hlow', himg, hvok, hvacc, Grow2.refl _, hlr, hscr, hsag, rfl,
        fun _ _ h1 h2 => (by rw [h1] at h2; cases h2),
        fun _ h1 h2 => absurd h2 (by lia), hpads, hma0, Moved.KeepFrom.refl _ _ _⟩
    refine sysv_ret_mem (d := 0) (by lia) (SepProp.Satisfies.mono ?_ hm')
    refine SepProp.entails_trans (ret_ent (V := V) x (r := t.regs.rsp.toBitVec)) ?_
    refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left ?_))
    refine SepProp.entails_trans (SepProp.pure_intro hphi) ?_
    intro h hp
    exact ⟨x.st, x.img, x.vi, x.sus, hp⟩
  case hf =>
    rename_i hge0
    have hge : x.sb ≤ t.regs.rdi.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.sb < 2 ^ 64 by lia)] at hge0
      exact hge0
    xjmpRe hgo with x
    case hdD => exact Nat.le_refl 0
    case hD => exact Nat.two_pow_pos 64
    case hmem => exact jmp_ent (V := V) x
    case hal => exact hal8
    case hdf => exact hdf
    case hargs =>
      exact ⟨⟨himg, hvok, hwf, hsb32, hlr, hscr, hsag, hlim, hrdi32, hge, (hnode hge).1, (hnode hge).2,
        hfit, hpads, hma0⟩, hlt⟩
    case hacc => exact ⟨hsacc, hvacc, harea, hscacc⟩
    case hstk => exact hstk
    case hout =>
      rintro m' st hsat (⟨hpc, hret, hkept, hres⟩ | ⟨hend, hframe⟩)
      · obtain ⟨hrsp, hdf', hsaved, hmemr⟩ := hret
        refine Runs.done (Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩)
        exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
          (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh2 => hh2)
            (fun _ hh2 => SepProp.Satisfies.mono
              (SepProp.sepConj_mono_left (post_go_to_kid hge)) hh2) hh) hmemr
      · exact Runs.done (Or.inr ⟨hend, hframe⟩)

theorem kidStep (V : Tables2) {k : Nat} (hk : XInfixAt Kid.code k) :
    ∀ n : Nat, (goBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_go") →
      (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid") :=
  fun n hgo => kid_meets_of_go V n hk hgo

end ConLecheX86.F2.Prove.Cap16.PartKid
