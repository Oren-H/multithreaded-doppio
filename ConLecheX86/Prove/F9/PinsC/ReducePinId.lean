import ConLecheX86.Prove.F9.PinsC.ReducePinCuts
import ConLecheX86.Prove.F9.PinsC.ReducePinModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

variable [XHost] (A : ArmsI)

/-! ## Two small facts about the store -/

/-- **An `intern` leaves its node at the handle it answers**: found (the index is the inverse of the node map,
`Store.WF.index`) or added at the old top (`gen_intern_node?`). -/
theorem rpid_intern_node {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) : st'.node? h = some v := by
  unfold Store.intern at hi
  split at hi
  · rename_i h0 hidx
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact (hwf.index v h0).mp hidx
  · rename_i hidx
    split at hi
    · simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      show Store.node? _ _ = _
      unfold Store.node?
      simp
    · cases hi

/-- A handle whose node is a term node holds an entry. -/
theorem rpid_node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i hn
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
    exact ⟨ent, hent⟩
  all_goals exact absurd hv (by simp)

/-- A handle a term decodes at holds a node. -/
theorem rpid_node_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ ent, st.nodes[h]? = some ent := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE, hv] at hd; simp at hd
  | some v => exact rpid_node_of_viewE hv

theorem rpid_liftC {C : CoreI} {α : Type} {m : WM C.CS α} (σ : DS C) {a : α} {c' : C.CS}
    (h : m σ.core = .ok (a, c')) : liftC C m σ = .ok (a, { σ with core := c' }) := by
  unfold liftC; rw [h]

/-- Two steps that keep everything but the core, composed. -/
theorem rpid_core_trans {C : CoreI} {σ0 σ σ' : DS C} (h1 : σ = { σ0 with core := σ.core })
    (h2 : σ' = { σ with core := σ'.core }) : σ' = { σ0 with core := σ'.core } := by
  rw [h2, h1]

theorem rpid_ne_of_beq_false {a b : BitVec 32} (h : (a == b) = false) : a ≠ b := by
  intro e; subst e; simp at h

/-- **The stack area below the entry's `rsp`** as the callee's area, the call's return cell and the three pushes
(`r` is the region's `rsp`, the entry's less 24). -/
theorem rpid_area (lo r : BitVec 64) (h : lo.toNat + 32 ≤ (r + 24#64).toNat) :
    memRegion lo ((r + 24#64).toNat - lo.toNat) =
      memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ (memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗
        (memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8))) := by
  have e0 : r + 24#64 - BitVec.ofNat 64 32 = r - 8#64 := by bv_omega
  rw [stack_split lo (r + 24#64) 32 h, e0]
  rw [show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have a1 : r - 8#64 + BitVec.ofNat 64 8 = r := by bv_omega
  have a3 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + 16#64 := by bv_omega
  rw [a1, a3]

/-! ## The region -/

section Regions

variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

set_option maxHeartbeats 4000000 in
/-- **The region `reduce_pin__id`**, both cases at once. -/
theorem kr_id_pf : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp) (x2 : QX T)
    (vx : Handle), (kcuts A x R ra t).Region (KPost x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) := by
  intro q cN σ1 g1 x1 F1 x2 vx
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hchkel, htg, hdq0, hgr1, hlo1,
    hfv1, hSp1, hmk, hrep2, happ, hrdi, hrsi⟩ := hpre
  have hKC' := hKC
  have hSp1' := hSp1
  have hSp' := hSp
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc0, hclose0, hmake0, hv0⟩ := hSp'
  obtain ⟨hS1, hB1, hst1, hV1, hlo1', hrep1, hqacc1, hclose1, hmake1, -⟩ := hSp1
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; bv_omega
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; bv_omega
  obtain ⟨g2, hent2, hgr2, hfv2, hlo2⟩ := hmake1 x2 hmk hrep2
  have hstore2 : stO A (withSt A σ1 x2.st) = x2.st := by
    show A.C.store (A.C.withStore σ1.core x2.st) = x2.st
    exact H.hL.sw σ1.core x2.st
  have hvxlive : A.LiveH (withSt A σ1 x2.st) vx := by
    refine H.hP.live_mpr _ _ (by rw [hstore2]; exact hrep2.img.wf) ?_
    rw [hstore2]
    have hn := rpid_intern_node (v := .e (.app q.v (hslot x1.hs (sCv q.b)))) hrep1.img.wf happ
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
    exact ⟨ent, hent⟩
  have hd2 : x2.st.decodeE (hslot x1.hs (sCv q.b)) = some (reduceCertVar (opName q.b)) :=
    ConLecheX86.Link.decodeE_ext hmk.2.2.1.1 (slots_cv hrep1.pins q.b)
  have hcvlive : A.LiveH (withSt A σ1 x2.st) (hslot x1.hs (sCv q.b)) := by
    refine H.hP.live_mpr _ _ (by rw [hstore2]; exact hrep2.img.wf) ?_
    rw [hstore2]
    exact rpid_node_of_decodeE hd2
  have hvxdec : ((A.C.store (withSt A σ1 x2.st).core).decodeE vx).isSome := by
    show ((stO A (withSt A σ1 x2.st)).decodeE vx).isSome
    rw [hstore2]
    exact ConLecheX86.Link.decodeE_isSome_of_view hrep2.img.wf (ConLecheX86.Link.viewE_of_node
      (rpid_intern_node (v := .e (.app q.v (hslot x1.hs (sCv q.b)))) hrep1.img.wf happ))
  have hcvdec : ((A.C.store (withSt A σ1 x2.st).core).decodeE (hslot x1.hs (sCv q.b))).isSome := by
    show ((stO A (withSt A σ1 x2.st)).decodeE _).isSome
    rw [hstore2, hd2]; rfl
  simp only [KMem, KStack]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by omega)]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hent2))) ?_
  have hdacc2 := hdacc
  obtain ⟨hwS, hwD, hwB⟩ := hdacc2
  have hr8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hrsp]; bv_omega
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hr8]; exact hsa.below (n := 32) (by omega)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; omega)
  have hst8 : StackAt 8 s.regs.rsp.toBitVec := by
    have hb := hsa.below (n := 24) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hrsp]] at hb
    exact hb.guard (by bv_omega)
  obtain ⟨hrd8, hwr8⟩ := hst8
  xrun hk
  xcallHe H.hD with ((⟨x.S, x.B, x.d, withSt A σ1 x2.st, g2, x.lo,
      ⟨1, vx, hslot x1.hs (sCv q.b)⟩⟩ : AArgs A DArgs)) (frame := F)
  case hd => decide
  case hmem =>
    simp only [defeqDC, amC, ACells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xentU
  case hal => dsimp only; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [defeqDC, amC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hbslot := (x1.hs[sCv q.b]?.getD (0#32)).isLt
    exact ⟨h14, h15, ⟨hrdi, by rw [hrsi]; simp [hslot]; omega, by decide, ⟨hvxlive, hvxdec⟩, ⟨hcvlive, hcvdec⟩⟩, hlo2,
      by bv_omega⟩
  case hacc =>
    simp only [defeqDC, amC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s'' _
  simp only [defeqDC, amC]
  refine wpS_open2 (fun bb p' hp => ?_)
  obtain ⟨hm2, hres2, hg2⟩ := hp
  simp only [resZ] at hres2
  obtain ⟨hrdF, -⟩ : StackAt 32 t.regs.rsp.toBitVec := hsa.guard (by omega)
  have hq0 : RdOK s.regs.rsp.toBitVec 8 := hrdF.within (by rw [hrsp]; bv_omega)
  have hq8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrdF.within (by rw [hrsp]; bv_omega)
  have hq16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrdF.within (by rw [hrsp]; bv_omega)
  have hq24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hrdF.within (by rw [hrsp]; bv_omega)
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' rfl hkept, by xdrop hm⟩
  xend
  have hbt : bb = true :=
    hres2.mp (rpid_ne_of_beq_false (a := BitVec.setWidth 32 s''.regs.rax.toBitVec) ‹_›)
  subst hbt
  obtain ⟨hd1, hc1⟩ := liftC_ok hdq0
  obtain ⟨hd2, hc2⟩ := liftC_ok hm2
  simp only [fvx] at hd2
  rw [hfv2, hfv1, ← hV0] at hd2
  rw [← hV0] at hd1
  have hR0 : q.x0.V.ovl = [] → ConLecheX86.Link.ResOK q.x0.env q.x0.st := by
    intro hov
    rw [hst0]
    refine H.hP.res x.S x.B x.σ x.g hv0 q.x0.env ?_ ?_
    · rw [← hst0, ← hV0]; exact hrep0.okv
    · rw [← hV0]; exact hov
  have hstA : A.C.store σ1.core = x1.st := hst1.symm
  have hwf1 : (A.C.store σ1.core).WF := by rw [hstA]; exact hrep1.img.wf
  have hpins1 : PinsOK (A.C.store σ1.core) x1.hs := by rw [hstA]; exact hrep1.pins
  have happ1 : (A.C.store σ1.core).mkApp q.v (hslot x1.hs (sCv q.b)) = some (vx, x2.st) := by
    rw [hstA]; exact happ
  have hcheck := checkReducePinH_of H.hL q.x0 hst0.symm hrep0.img.wf hrep0.pins hrep0.okv hR0
    hchkel.1 hchkel.2.1 hchkel.2.2.1 hchkel.2.2.2 htg hd1 hwf1 hpins1 happ1 hd2
  have hlift := rpid_liftC (σ := x.σ) hcheck
  have hσ' : p'.1 = { x.σ with core := p'.1.core } := rpid_core_trans (rpid_core_trans hc1 rfl) hc2
  rw [← hσ'] at hlift
  unfold KPost reducePinC
  refine amC_ret A (v := ()) (σ' := p'.1) (g' := p'.2) ?_ rfl ?_ ?_ ?_ trivial ?_ ?_
  · rw [hsp']; bv_omega
  · exact ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
  · exact hkept
  · simp only [hr, fvx, ← hV0, H.hK, CInfoH.cv]
    exact hlift
  · exact A.grows_trans hgr1 (A.grows_trans hgr2 hg2)
  have hn32 : x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec + 24#64).toNat := by rw [← hsp']; omega
  rw [hsp', rpid_area x.lo s.regs.rsp.toBitVec hn32]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _))))))) hm
  simp only [ACells] at hm' ⊢
  xnormt
  xsep hm'

/-- **`id`, Bool**: the view closed, `defeq(vx, BI_CERTVAR_BOOL, 1)`, the pops, the return. -/
theorem kr_id_bool_pf : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp)
    (x2 : QX T) (vx : Handle), q.b = false →
    (kcuts A x R ra t).Region (KPost x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) :=
  fun q cN σ1 g1 x1 F1 x2 vx _ => kr_id_pf hk H x R ra t q cN σ1 g1 x1 F1 x2 vx

/-- **`id`, Nat**: the view closed, `defeq(vx, BI_CERTVAR_NAT, 1)`, the pops, the return. -/
theorem kr_id_nat_pf : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp)
    (x2 : QX T) (vx : Handle), q.b = true →
    (kcuts A x R ra t).Region (KPost x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) :=
  fun q cN σ1 g1 x1 F1 x2 vx _ => kr_id_pf hk H x R ra t q cN σ1 g1 x1 F1 x2 vx

end Regions

end ConLecheX86.Prove.F9.PinsC.ReducePin
