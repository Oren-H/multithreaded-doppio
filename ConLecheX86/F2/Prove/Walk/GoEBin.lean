import ConLecheX86.F2.Prove.Walk.GoECuts
import ConLecheX86.F2.Prove.Store.MkApp2Kids

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk.GoM

variable [XHost]

/-- The units of a binder node: the type, the body. -/
theorem bin_units {us : List (BitVec 32)} {h : Nat} {lam : Bool} {ty b : Nat}
    (hf : FieldsOK2 us h (.e (GoM.binNode lam ty b))) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b := by
  cases lam <;> exact hf

theorem bin_three {lam : Bool} {ty b : Nat} : (Node.e (GoM.binNode lam ty b)).units = 3 := by cases lam <;> rfl

/-- The model run of a binder at the saturated depth. -/
theorem go_bin_edge {args : Array Handle} {n k : Nat} {st st1 st2 : Store} {h ty b ty' r : Handle} {d : Nat} {lam : Bool}
    (hv : st.viewE? h = some (GoM.binNode lam ty b)) (ht : ty < h) (hb : b < h) (hdl : ¬ d < satLbr)
    (h1 : instRevEnterF2 memoNever args n k ty d { st := st } = some (ty', { st := st1 }))
    (hm : GoM.mkB lam st1 ty' b = some (r, st2)) :
    instRevGoF2 memoNever args n k h d { st := st } = some (r, { st := st2 }) := by
  cases lam
  · exact go_forallE_edge hv ht hb hdl h1 hm
  · exact go_lam_edge hv ht hb hdl h1 hm

set_option maxHeartbeats 8000000 in
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) {V : Tables2}
    {dm dd : Nat} (ih : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goEC V dm dd).args x t.noMem) (hacc : (goEC V dm dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.bin lam ty b) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hv⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpE, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpE hcut hrsp hsa hva
  have hc0 : GoM.StOK x t.regs.r14.toBitVec (GoM.St.init x) := StOK.initE hargs hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hbpE' : s.regs.rbp.toBitVec.toNat = satLbr := by rw [hbp]; exact hbpE
  obtain ⟨hth, hbh, ⟨et, hkid⟩, ⟨eb, heb⟩⟩ := GoM.kids_bin hdec hv
  have hdlE : ¬ t.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpE]; exact Nat.lt_irrefl _
  obtain ⟨v, hv', -, hfl, hspan⟩ := GoM.node_at hok hdec
  rw [hv] at hv'
  cases hv'
  have hkid32 : ty < 2 ^ 32 := handle_lt32 hc0.ok.wf hkid
  obtain ⟨hkv, hkl⟩ := kid_unit hok hc0 (j := 1) hv (by rw [bin_three]; lia) (bin_units hfl).1 hkid32
  have hbxB : s.regs.rbx.toBitVec = t.regs.rdi.toBitVec := by rw [hbx]
  rw [← hbxB] at hkv hkl
  have hfw := (MkApp.kid_facts2 hc0.ok (show (x.st.decodeE ty).isSome from by rw [hkid]; rfl)).2.1
  have hsac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by
    rw [h14, h15]; exact hsa.of_grow hc0.grow
  have hS := hsac.state
  have hB := hsac.arena
  try simp only [GoM.St.init] at hkv hkl hfw
  have hfw' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat <
      x.img.us.length := by rw [hkv]; have := hc0.grow.len; lia
  simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    have hne : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16)) == 65535#32) = false := by assumption
    rw [hkv] at hne
    have hct := GoM.cut_of_ne hc0.ok hkid (rng_ne hne)
    have hen : GoM.Enter x ty t.regs.rbp.toBitVec.toNat x.st ty x.st := by
      rw [GoM.Enter, hbpE]; exact enter_cut hct
    xcut (.binT lam b (GoM.St.init x) ty)
    · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp⟩, hkv, ⟨ty, hv⟩, fun r st3 hm3 => go_bin_edge hv hth hbh hdlE hen hm3,
        by show (x.st.decodeE ty).isSome; rw [hkid]; rfl, by show (x.st.decodeE b).isSome; rw [heb]; rfl, hc0⟩
    · rw [hsp, h14, h15] at hm
      simp only [GoM.frame5, GoM.cellsAt, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
        StateCells]
      xsep hm
  ·
    have heq : BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16)) = 65535#32 := by assumption
    rw [hkv] at heq
    have hnt := GoM.nocut_of_eq hc0.ok hkid (rng_eq heq)
    refine GoM.kid_callE (x := x) (c := GoM.St.init x) (E := et) (cw := x.c48)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ GoM.keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ GoM.slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [GoM.cellsAtW, GoM.St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine GoM.kid_argsEE hargs hc0 (hc0.noLPE hargs hv (GoM.kid_binL lam ty b) hkid hkid) ?_ ?_ ?_ ?_ ?_ (by exact h13)
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat < 2 ^ 32
        rw [hkv]; exact hkid32
      · show x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = some et
        rw [hkv]; exact hkid
      · exact hbp
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat satLbr = false
        rw [hkv]; exact hnt
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact GoM.kid_accE (dd := dd) hacc hc0 h14 h15
    · exact GoM.stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (GoM.go_exh (dm := dm) (h2.trans h14) (h3.trans h15) h4 (GoM.Kept.trans' hkept h5)
        (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb (GoM.any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty t.regs.rbp.toBitVec.toNat { st := x.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hbp, ← hkv]; exact hrun
      obtain ⟨hc1, hen, ⟨E', hE'⟩, hxt⟩ := hc0.kidE hkn (by rw [hbpE]; exact hnt) hkid hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      xrun hk
      xcut (.binT lam b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp⟩, hrax, ⟨ty, hv⟩, fun r st3 hm3 => go_bin_edge hv hth hbh hdlE hen hm3,
          by show (st'.decodeE _).isSome; rw [hE']; rfl, by show (st'.decodeE b).isSome; rw [decodeE_ext hxt heb]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [GoM.frame5, GoM.cellsAt, GoM.cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
          StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoE
