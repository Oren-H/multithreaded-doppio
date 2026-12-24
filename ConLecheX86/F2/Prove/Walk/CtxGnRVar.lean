import ConLecheX86.F2.Prove.Walk.CtxGoREntry
import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.CtxGnStep
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.F2.Prove.Walk.JmpTail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

open ConLecheX86.F2.Prove.Walk.CtxGo (clE_go clE_cut clE_old cl_leaf cl_fvar_in cl_fvar_far cl_fvar_out cl_app_run cl_lam_run cl_forallE_run cl_letE_run cl_proj_run cl_app_same cl_lam_same
  cl_forallE_same cl_letE_same cl_proj_same internE2_self)
open ConLecheX86.F2.Prove.Walk.CtxGo (clE_grows' low_lt ClP.mono)

open ConLecheX86.F2.Prove.Walk.CtxGo (rFvar_lo fv_idx wpS_rd' fvb_arg)

variable [XHost]

/-- What the three cuts of a variable share of the entry. -/
structure FvFacts {V : Tables2} (mk dd : Nat) (x : GnArgs V) (t s : MachineData) (ra : Int64) (i ty : Nat) : Prop where
  hok : StoreImgOK2 x.st x.img
  hvok : V.ok x.st x.img x.vi
  r13 : s.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32
  hd32 : x.d < 2 ^ 32
  hk32 : x.vs.length < 2 ^ 32
  nest : Nest x.toCtxArgs s.regs.r14.toBitVec s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat
  hh32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32
  hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32
  hrdi : s.regs.rdi.toBitVec.toNat = hOf t
  hrsi : s.regs.rsi.toBitVec.toNat = cOf t
  hv : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.fvar i ty)
  hi32 : i < 2 ^ 32
  hu2 : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).toNat = i
  hspan : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length
  hcap : x.img.us.length ≤ 2 ^ 32
  hrs0 : RdOK s.regs.rsp.toBitVec 8
  hD : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = x.d
  hK : (s.regs.r13.toBitVec >>> 32).toNat = x.vs.length
  hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)

theorem fv_facts {V : Tables2} {mk dd : Nat} {x : GnArgs V} {t s : MachineData} {ra : Int64} {i ty : Nat} (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hargs : (ctxGnC V mk dd).args x s) (hacc : (ctxGnC V mk dd).acc x s) (hstk : StackOK dd s)
    (hv : x.st.viewE? (hOf t) = some (.fvar i ty)) : FvFacts mk dd x t s ra i ty := by
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨-, hvacc, -⟩ := id hacc
  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.fvar i ty) := by rw [hrdi]; exact hv
  have hi32 := rFvar_idx_lt hok.wf hv'
  obtain ⟨-, hfo, hspan, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv'
  have hfo' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack i ty := hfo
  have hspan' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    simp only [Node.units, Node.small, Node.words] at hspan; simpa using hspan
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  exact ⟨hok, hvok, h13, hd32, hk32.1, hk32.2, hh32, by lia, hrdi, by rw [hsi], hv', hi32, rFvar_lo hfo' hi32, hspan',
    by rw [hok.arena.len]; exact hok.wf2.cap_le, hrs0, rFvar_d h13 hd32, rFvar_k h13 hd32, LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst hk32.2.plc⟩

set_option maxHeartbeats 4000000 in
theorem r_fvar {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region (GnOut V mk dd x R ra t) .fvar := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, i, ty, hv⟩ := hpre
  have H := fv_facts (ra := ra) hdi hsi hsaved hargs hacc0 hstk hv
  obtain ⟨hw5, hpl⟩ := H.nest.word H.hv
  unfold PlaceOK InPlace at hpl
  rw [← hw5] at hpl
  have hcwl : x.cw.length = 262144 := H.nest.len
  have hrdE : RdOK (s.regs.r14.toBitVec + 277872640#64) 1048576 := H.nest.rd
  have hspan := H.hspan
  have hcap := H.hcap
  have hh32 := H.hh32
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := (id hacc0).1.2.1
  obtain ⟨u5, hu5⟩ : ∃ u, u = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32 := ⟨_, rfl⟩
  have hI : (BitVec.setWidth 64 u5).toNat = u5.toNat := by rw [BitVec.toNat_setWidth]; have := u5.isLt; lia
  have hult := rFvar_ult hI H.hD H.hK u5.isLt H.hd32 H.hk32

  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  rw [ctxGnC_pre]
  simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hrdi := H.hrdi
  have hv' := H.hv
  have hN : ¬ (u5.toNat < 65536 ∧ (x.cw.getD (4 * u5.toNat) 0#32).toNat = s.regs.rdi.toBitVec.toNat ∧ x.d ≤ u5.toNat ∧ u5.toNat < x.d + x.vs.length) →
      ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) ∧ (farNum i = true ∨ x.vs.idxOf? (hOf t) = none) := by
    intro h
    rw [hu5] at h
    rcases hpl with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 h
    · exact ⟨i, ty, hv, by rw [← hrdi]; exact h1⟩
  have hY : u5.toNat < 65536 → (x.cw.getD (4 * u5.toNat) 0#32).toNat = s.regs.rdi.toBitVec.toNat → x.d ≤ u5.toNat ∧ u5.toNat < x.d + x.vs.length →
      clGoF2 x.d x.vs (hOf t) (cOf t) x.st = x.st.internE2 (.bvar (cOf t + (x.vs.length - 1 - (u5.toNat - x.d)))) := by
    intro h1 h2 h3
    rcases hpl with ⟨-, h4, h5⟩ | ⟨h4, -⟩
    · rw [← hu5, hrdi] at h5
      exact cl_fvar_in hv h4 h5
    · rw [← hu5] at h4
      exact absurd ⟨h1, h2, h3.1, h3.2⟩ h4
  have hj : x.d ≤ u5.toNat ∧ u5.toNat < x.d + x.vs.length →
      (BitVec.setWidth 64 u5 - BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = u5.toNat - x.d := by
    intro h
    have hD := H.hD
    have h5 := u5.isLt
    rw [BitVec.toNat_sub, hD, hI]
    lia
  have hK := H.hK
  have hd32 := H.hd32
  clear H hpl
  replace hN := fun (_ : Unit) => hN
  replace hY := fun (_ : Unit) => hY
  replace hj := fun (_ : Unit) => hj
  replace hult := fun (_ : Unit) => hult
  by_cases hp : u5.toNat < 65536
  · have h16 := fv_idx hI hp
    have hoff : (s.regs.r14.toBitVec + BitVec.setWidth 64 u5 <<< 4 + 277872640#64 - (s.regs.r14.toBitVec + 277872640#64)).toNat = 16 * u5.toNat := by
      rw [BitVec.add_comm s.regs.r14.toBitVec, BitVec.add_assoc, BitVec.add_sub_cancel]
      exact h16
    have hRd : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 u5 <<< 4 + 277872640#64) 4 := RdOK.within hrdE (by rw [hoff]; lia)
    subst hu5
    xnormt
    refine wpS_rd' (v := x.cw.getD (4 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat) 0#32)
      (by
        rw [show 4 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat = 16 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat / 4 by lia]
        exact X86WP.Heap.MemRd.of_words32_in (a := s.regs.r14.toBitVec + 277872640#64) (vs := x.cw) (by xent) hoff (by lia) (by lia)) (fun hr => ?_)
    clear hoff h16 hrdE hcwl
    as_aux_lemma =>
      xrun hk
      ·
        rename_i h
        exfalso
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
        exact h hp
      ·
        rename_i h
        xcut .num
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hN () (fun h' => by
            have e : x.cw.getD (4 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
              apply BitVec.eq_of_toNat_eq
              rw [h'.2.1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hh32]
            rw [e, beq_self_eq_true] at h
            exact absurd h (by decide))⟩
        · rw [ctxGnC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        rename_i h
        xcut .num
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hN () (fun h' => by
            have h2 := (hult ()).mpr h'.2.2
            rw [h] at h2
            exact absurd h2 (by decide))⟩
        · rw [ctxGnC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        rename_i he _ _ h
        have hr2 := (hult ()).mp h
        have he' := congrArg BitVec.toNat he
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hh32] at he'
        xcut (.fvb ((x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat - x.d))
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hj () hr2, hK, by lia, hY () hp he' hr2⟩
        · rw [ctxGnC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  · subst hu5
    xnormt
    as_aux_lemma =>
      xstep 4
      ·
        xcut .num
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hN () (fun h' => hp h'.1)⟩
        · rw [ctxGnC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      · rename_i h
        exfalso
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
        exact hp h

set_option maxHeartbeats 4000000 in
theorem r_num {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region (GnOut V mk dd x R ra t) .num := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, i, ty, hv, hnp⟩ := hpre
  have H := fv_facts (ra := ra) hdi hsi hsaved hargs hacc0 hstk hv
  have hspan := H.hspan
  have hcap := H.hcap
  have hh32 := H.hh32
  have hrs0 := H.hrs0
  have hrdi := H.hrdi
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := (id hacc0).1.2.1
  obtain ⟨u2, hu2⟩ : ∃ u, u = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 := ⟨_, rfl⟩
  have hui : u2.toNat = i := by rw [hu2]; exact H.hu2
  have hI : (BitVec.setWidth 64 u2).toNat = i := by rw [BitVec.toNat_setWidth, hui]; have := H.hi32; lia
  have hult := rFvar_ult hI H.hD H.hK H.hi32 H.hd32 H.hk32
  have hj : x.d ≤ i ∧ i < x.d + x.vs.length → (BitVec.setWidth 64 u2 - BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = i - x.d := by
    intro h
    have hD := H.hD
    have h5 := H.hi32
    rw [BitVec.toNat_sub, hD, hI]
    lia
  have hK := H.hK
  have hE := H.hE
  have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
    simp only [BitVec.toNat_setWidth]; rw [← hrdi]; lia
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hok, hvok, -, -, hk32, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
  have hplc0 : PwOK x.st x.opened x.pw := hk32.2.plc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact (id hacc0).2.1
  have hpost : ((farNum i = true ∧ ¬ (x.d ≤ i ∧ i < x.d + x.vs.length)) ∨ (farNum i = false ∧ x.vs.idxOf? (hOf t) = none)) →
      ∀ q : MachineData, q.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ⊢ (ctxGnC V mk dd).post x t.noMem q.noMem := by
    intro hn q hq
    exact post_of x.st x.img x.vi x.ws x.pw x.gen x.c48 ⟨by rw [hq, hx32]; exact cl_fvar_out hv hn, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
      fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hplc0⟩
  have hfar : farNum i = decide (65536 ≤ i ∧ i < 536870912) := rfl
  clear H hE
  rw [ctxGnC_pre]
  simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  subst hu2
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      rename_i ha hb _ _ h
      have hr2 := hult.mp h
      have hf : farNum i = true := by
        simp only [BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq, BitVec.toNat_ofNat, hui] at ha hb
        rw [hfar]
        exact decide_eq_true (by lia)
      xcut (.fvb (i - x.d))
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hj hr2, hK, by lia,
          by rw [cl_fvar_far hv hf hr2, show x.d + x.vs.length - 1 - i = x.vs.length - 1 - (i - x.d) by lia]⟩
      · rw [ctxGnC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
    ·
      rename_i h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by lia) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hui] at h
          rw [hfar]
          exact decide_eq_false (by lia)
        exact Or.inr ⟨hf, hnp.resolve_left (by rw [hf]; decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm
    ·
      rename_i h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by lia) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = false := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hui] at h
          rw [hfar]
          exact decide_eq_false (by lia)
        exact Or.inr ⟨hf, hnp.resolve_left (by rw [hf]; decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm
    ·
      rename_i ha hb _ _ h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by lia) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = true := by
          simp only [BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq, BitVec.toNat_ofNat, hui] at ha hb
          rw [hfar]
          exact decide_eq_true (by lia)
        exact Or.inl ⟨hf, fun h' => by have h2 := hult.mpr h'; rw [h] at h2; exact absurd h2 (by decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_fvb {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (fcuts V mk dd x R ra t).Region (GnOut V mk dd x R ra t) (.fvb j) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hcx, hdx, hjn, hrun0⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst hk32.2.plc
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hix := fvb_arg (C := s.regs.rsi.toBitVec) hcx hdx hjn hk32.1 hc32
  rw [ctxGnC_pre]
  simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      rename_i hg
      have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hg; lia
      have hdd' := hdd hge'
      have hmk : mk ≤ dd := by lia
      have hbv := Contract.Meets.mono_room hc.bvar hmk hd64
      refine exit_runs (fun m hm' => ?_)
      refine jmp_tail hbv (C := ctxGnC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
        (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
        (F := CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48))
        ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends
        (fun _ hst => Or.inl (Or.inl hst))
      case hsp => exact hsp
      case hsv => exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      case hkp => exact hkept
      case hdf => exact hdf
      case hal => exact hal
      case hd => lia
      case hargs => exact ⟨hok, hvok, trivial⟩
      case hacc => exact ⟨hacc, hvacc, trivial⟩
      case hstk => exact hstk
      case hm =>
        dsimp only
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, MachineData.noMem, StoreCells2, HotCellsApp2,
          HotCells, CxCells, LiftCells, sepConj_emp]
        xsep hm'
      case hpost =>
        intro u
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, sepExists_sepConj]
        refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
        rw [sepConj_assoc]
        refine pure_elim fun hφ => ?_
        obtain ⟨hmk, hok', hvok', hvacc2, hgr, -⟩ := hφ
        rw [hix, hrsi] at hmk
        have hX : Ext x.st st' := internE_ext hok.wf hmk
        have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (u.regs.rax.toBitVec.toNat, st') := by
          rw [hrun0]; exact hmk
        rw [h14] at hvacc2
        have hls := LS.OK.after_mk hE hX hok' hvok' hvacc2 hgr
        refine entails_trans ?_ (post_of (mk := mk) (dd := dd) (t := t) (st := u) st' img' vi' x.ws x.pw x.gen x.c48
          ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hls.memo, hls.stamps, hls.live, hls.ptop, hls.plc⟩)
        simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, sepConj_emp]
        rw [← h14, ← h15]
        xent
      case hends =>
        intro a u h
        obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
        exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩

end ConLecheX86.F2.Prove.Walk.CtxGn
