import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.CtxGoStep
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

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

omit [XHost] in
/-- The index read `movl 8(%r15,%rdi,4), %ecx` of a free variable: unit `h + 2`, the low half of
`u64At us (h + 2) = pack idx ty`. -/
theorem rFvar_lo {us : List (BitVec 32)} {j i ty : Nat} (hf : u64At us j = pack i ty) (hi : i < 2 ^ 32) :
    (us.getD j 0#32).toNat = i := by
  have h := u64At_low us j
  rw [hf] at h
  simp only [pack, BitVec.toNat_ofNat] at h
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← h]
  omega

omit [XHost] in
/-- A variable's place word, zero-extended, times 16. -/
theorem fv_idx {q : BitVec 64} {p : Nat} (hq : q.toNat = p) (hp : p < 65536) : (q <<< 4).toNat = 16 * p := by
  rw [BitVec.toNat_shiftLeft, hq, Nat.shiftLeft_eq]; omega

/-- What the three cuts of a variable share of the entry. -/
structure FvFacts {V : Tables2} (mk dd : Nat) (x : CtxArgs V) (t s : MachineData) (ra : Int64) (i ty : Nat) : Prop where
  hok : StoreImgOK2 x.st x.img
  hvok : V.ok x.st x.img x.vi
  r13 : s.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32
  hd32 : x.d < 2 ^ 32
  hk32 : x.vs.length < 2 ^ 32
  nest : Nest x s.regs.r14.toBitVec s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat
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

theorem fv_facts {V : Tables2} {mk dd : Nat} {x : CtxArgs V} {t s : MachineData} {ra : Int64} {i ty : Nat} (hdi : s.regs.rdi = t.regs.rdi) (hsi : s.regs.rsi = t.regs.rsi)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hargs : (ctxGoC V mk dd).args x s) (hacc : (ctxGoC V mk dd).acc x s) (hstk : StackOK dd s)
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
  exact ⟨hok, hvok, h13, hd32, hk32.1, hk32.2, hh32, by simp only [absLim] at hc0; omega, hrdi, by rw [hsi], hv', hi32, rFvar_lo hfo' hi32, hspan',
    by rw [hok.arena.len]; exact hok.wf2.cap_le, hrs0, rFvar_d h13 hd32, rFvar_k h13 hd32, LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst hk32.2.plc⟩

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : X86WP.MemRd (Satisfies P) a w v)
    (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

set_option maxHeartbeats 4000000 in
/-- **The region of `ctx_go__fvar`**: the variable is in the nest by its place: to `ctx_go__fvb` with `rcx = p - d`, `rdx = n`; else to `ctx_go__num`. -/
theorem r_fvar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) .fvar := by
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
  have hI : (BitVec.setWidth 64 u5).toNat = u5.toNat := by rw [BitVec.toNat_setWidth]; have := u5.isLt; omega
  have hult := rFvar_ult hI H.hD H.hK u5.isLt H.hd32 H.hk32

  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  rw [ctxGoC_pre]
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
    omega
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
    have hRd : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 u5 <<< 4 + 277872640#64) 4 := RdOK.within hrdE (by rw [hoff]; omega)
    subst hu5
    xnormt
    refine wpS_rd' (v := x.cw.getD (4 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat) 0#32)
      (by
        rw [show 4 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat = 16 * (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat / 4 by omega]
        exact X86WP.Heap.MemRd.of_words32_in (a := s.regs.r14.toBitVec + 277872640#64) (vs := x.cw) (by xent) hoff (by omega) (by omega)) (fun hr => ?_)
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
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        rename_i h
        xcut .num
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hN () (fun h' => by
            have h2 := (hult ()).mpr h'.2.2
            rw [h] at h2
            exact absurd h2 (by decide))⟩
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        rename_i he _ _ h
        have hr2 := (hult ()).mp h
        have he' := congrArg BitVec.toNat he
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hh32] at he'
        xcut (.fvb ((x.img.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32).toNat - x.d))
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hj () hr2, hK, by omega, hY () hp he' hr2⟩
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
  · subst hu5
    xnormt
    as_aux_lemma =>
      xstep 4
      ·
        xcut .num
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hN () (fun h' => hp h'.1)⟩
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      · rename_i h
        exfalso
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
        exact hp h

/-- The argument of the maker: `c + (n - 1 - j)`. -/
theorem fvb_arg {C J N : BitVec 64} {j n : Nat} (hJ : J.toNat = j) (hN : N.toNat = n) (hj : j < n) (hn : n < 2 ^ 32) (hc : C.toNat < 2 ^ 32) :
    (C + (N - J) - 1#64).toNat = C.toNat + (n - 1 - j) := by
  have := J.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hJ, hN]
  omega

set_option maxHeartbeats 4000000 in
/-- **The region of `ctx_go__num`**: the variable is not in the nest by its place. From the depth 65,536 on its number is its depth: in `[d, d + n)` it is closed (to
`ctx_go__fvb`); every other variable is kept: the handle itself, the memory as it came. -/
theorem r_num {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) .num := by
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
  have hI : (BitVec.setWidth 64 u2).toNat = i := by rw [BitVec.toNat_setWidth, hui]; have := H.hi32; omega
  have hult := rFvar_ult hI H.hD H.hK H.hi32 H.hd32 H.hk32
  have hj : x.d ≤ i ∧ i < x.d + x.vs.length → (BitVec.setWidth 64 u2 - BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = i - x.d := by
    intro h
    have hD := H.hD
    have h5 := H.hi32
    rw [BitVec.toNat_sub, hD, hI]
    omega
  have hK := H.hK
  have hE := H.hE
  have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
    simp only [BitVec.toNat_setWidth]; rw [← hrdi]; omega
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hok, hvok, -, -, hk32, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
  have hplc0 : PwOK x.st x.opened x.pw := hk32.2.plc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact (id hacc0).2.1
  have hpost : ((farNum i = true ∧ ¬ (x.d ≤ i ∧ i < x.d + x.vs.length)) ∨ (farNum i = false ∧ x.vs.idxOf? (hOf t) = none)) →
      ∀ q : MachineData, q.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) →
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw) ⊢ (ctxGoC V mk dd).post x t.noMem q.noMem := by
    intro hn q hq
    exact post_of x.st x.img x.vi x.ws x.pw ⟨by rw [hq, hx32]; exact cl_fvar_out hv hn, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
      fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hplc0⟩
  have hfar : farNum i = decide (65536 ≤ i ∧ i < 536870912) := rfl
  clear H hE
  rw [ctxGoC_pre]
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
        exact decide_eq_true (by omega)
      xcut (.fvb (i - x.d))
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hj hr2, hK, by omega,
          by rw [cl_fvar_far hv hf hr2, show x.d + x.vs.length - 1 - i = x.vs.length - 1 - (i - x.d) by omega]⟩
      · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
    ·
      rename_i h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hui] at h
          rw [hfar]
          exact decide_eq_false (by omega)
        exact Or.inr ⟨hf, hnp.resolve_left (by rw [hf]; decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm
    ·
      rename_i h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = false := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hui] at h
          rw [hfar]
          exact decide_eq_false (by omega)
        exact Or.inr ⟨hf, hnp.resolve_left (by rw [hf]; decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm
    ·
      rename_i ha hb _ _ h
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (hpost ?_ _ rfl)))) ?_
      · have hf : farNum i = true := by
          simp only [BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq, BitVec.toNat_ofNat, hui] at ha hb
          rw [hfar]
          exact decide_eq_true (by omega)
        exact Or.inl ⟨hf, fun h' => by have h2 := hult.mpr h'; rw [h] at h2; exact absurd h2 (by decide)⟩
      · simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15]
        xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `ctx_go__fvb`**: the stack guard (give up), then the tail jump to `st_mk_bvar (c + (n - 1 - j))`. -/
theorem r_fvb {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : CtxArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (fcuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) (.fvb j) := by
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
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [absLim] at hc0; omega
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hix := fvb_arg (C := s.regs.rsi.toBitVec) hcx hdx hjn hk32.1 hc32
  rw [ctxGoC_pre]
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
        simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
      have hdd' := hdd hge'
      have hmk : mk ≤ dd := by omega
      have hbv := Contract.Meets.mono_room hc.bvar hmk hd64
      refine exit_runs (fun m hm' => ?_)
      refine jmp_tail hbv (C := ctxGoC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
        (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
        (F := CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw)
        ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends
        (fun _ hst => Or.inl hst)
      case hsp => exact hsp
      case hsv => exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      case hkp => exact hkept
      case hdf => exact hdf
      case hal => exact hal
      case hd => omega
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
        refine entails_trans ?_ (post_of (mk := mk) (dd := dd) (t := t) (st := u) st' img' vi' x.ws x.pw
          ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hls.memo, hls.stamps, hls.live, hls.ptop, hls.plc⟩)
        simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, sepConj_emp]
        rw [← h14, ← h15]
        xent
      case hends =>
        intro a u h
        obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
        exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩

/-! ## The entry `ctx_go` -/

omit [XHost] in
/-- The tag byte of a viewed node's header unit is its tag. -/
theorem rEntry_hdr_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) := by
  obtain ⟨⟨res, hh⟩, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  exact hh.tag

omit [XHost] in
/-- The low byte of a unit is the field `[0, 8)` of its header word. -/
theorem rEntry_tag8 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  show (us.getD j 0#32).toNat % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  rw [Nat.mod_eq_of_lt (by omega : (us.getD j 0#32).toNat < 2 ^ 64)]

omit [XHost] in
/-- **The slot `j` of the area as three cells at the text's addresses**: `w` is the slot word, the slot's address
less 2097152, so the key, the stamp and the result sit at `w + 2097152`, `w + 2097160`, `w + 2097164`. -/
theorem slot_cells_at (a w : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : w + 2097152#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = (((w + 2097152#64) ↦₆₄ wKey ws j) ∗ (((w + 2097160#64) ↦₃₂ wGen ws j) ∗
      (((w + 2097164#64) ↦₃₂ wRes ws j) ∗ ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) := by
  have e8 : w + 2097160#64 = w + 2097152#64 + 8#64 := by
    rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
  have e12 : w + 2097164#64 = w + 2097152#64 + 12#64 := by
    rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
  have := ConLecheX86.Prove.F11.slot_split a ws (J := 16 * j) (by omega) (by omega)
  rw [show 16 * j / 16 = j by omega] at this
  rw [this, e8, e12, hA]

set_option maxHeartbeats 4000000 in
/-- **The region of the entry `ctx_go`**: the tag 2 (to `ctx_go__fvar`), the key
`h | c << 32` and its slot in kind 2, the probe: the hit returns the slot's result (the memo invariant `ClP`
says it is the walk's, with the store unchanged); otherwise to `ctx_go__miss`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : CtxArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  rw [ctxGoC_pre]
  simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [absLim] at hc; omega
  have hkey : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = keyOf t := by
    rw [key_or hh32 hc32, keyOf, hdi, hsi]
  have hrcx : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 2097152#64).toNat = x.wbase.toNat + 16 * slotIx t := by
    rw [slot_addr _ _ hnw, hkey]; rfl
  have hslot : 2 * slotIx t + 1 < x.ws.length := by
    have := slotOf_lt (keyOf t)
    rw [hlen]; unfold slotIx kslot absWalkKind; simp only [kSlots, aWords, kWords] at *; omega
  have hwA2 : WrOK x.wbase 16777216 := hwA
  have hlen2 : x.ws.length = 2097152 := hlen
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hh32t : hOf t < 2 ^ 32 := by rw [← hrdi]; exact hh32
  have hc16 : cOf t < 2 ^ 31 := by
    have h := hc; simp only [absLim] at h; unfold cOf; rw [← hsi]; omega
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (.e v) := rEntry_hdr_tag hok hv
  as_aux_lemma =>
    xrun hk
    ·
      have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by assumption
      have hb : ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) := by
        have e := congrArg BitVec.toNat h1
        rw [rEntry_tag8, htag] at e
        obtain ⟨i, ty, rfl⟩ := (rEntry_tag2 v).mp e
        exact ⟨i, ty, by rw [← hrdi]; exact hv⟩
      xcut .fvar
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hb⟩
      · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; exact hm
    ·
      have hnb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false →
          ∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty) := by
        intro h1 i ty hi
        rw [← hrdi, hv] at hi
        cases hi
        have e : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = 2 := by
          rw [rEntry_tag8, htag]; rfl
        have e' : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := BitVec.eq_of_toNat_eq e
        rw [e'] at h1; exact absurd h1 (by decide)
      have hnb' := hnb (by assumption)
      have hrcS : (slotAddr x t + 2097152#64).toNat = x.wbase.toNat + 16 * slotIx t := by
        have := slotOf_lt (keyOf t)
        rw [slotAddr, BitVec.sub_add_cancel]
        unfold slotIx kslot absWalkKind at *
        simp only [kSlots, aWords, kWords] at *
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hrcA : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64) + 2097152#64) = slotAddr x t + 2097152#64 := BitVec.eq_of_toNat_eq (by rw [hrcx, hrcS])
      have hrc0 : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64)) = slotAddr x t := by
        rw [← BitVec.add_sub_cancel (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 |||
          s.regs.rdi.toBitVec)) >>> 44 &&& 18446744073709551600#64)) 2097152#64, hrcA, BitVec.add_sub_cancel]
      rw [hrcA] at hrcx
      clear hrcS hrcA
      rw [hrc0]
      clear hrc0
      obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrcx hnw (by rw [← hlen]; exact hslot)
      generalize (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = ky at hkey ⊢
      generalize hw : slotAddr x t = w at hrcx ho0 ho8 ho12 ⊢
      generalize hj : slotIx t = j at hrcx ho0 ho8 ho12 hslot
      have hA : w + 2097152#64 = x.wbase + BitVec.ofNat 64 (16 * j) := by
        have := (w + 2097152#64).isLt
        apply BitVec.eq_of_toNat_eq
        rw [hrcx, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      clear hrcx
      have e8 : w + 2097160#64 = w + 2097152#64 + 8#64 := by rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
      have e12 : w + 2097164#64 = w + 2097152#64 + 12#64 := by rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
      have ho8' : (w + 2097160#64 - x.wbase).toNat = 16 * j + 8 := by rw [e8]; exact ho8
      have ho12' : (w + 2097164#64 - x.wbase).toNat = 16 * j + 12 := by rw [e12]; exact ho12
      clear ho8 ho12
      have hrd0 : RdOK (w + 2097152#64) 8 := RdOK.within_wr hwA2 (by omega)
      have hrd8 : RdOK (w + 2097160#64) 4 := RdOK.within_wr hwA2 (by omega)
      have hrd4 : RdOK (w + 2097164#64) 4 := RdOK.within_wr hwA2 (by omega)
      have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
        have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
        exact this
      rw [slot_cells_at x.wbase w x.ws j hA hslot]
      xnormt
      xstep
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hkey, hw.symm,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]
          rw [slot_cells_at x.wbase w x.ws j hA hslot]; xsep hm
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hkey, hw.symm,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [ctxGoC_pre]; simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]
          rw [slot_cells_at x.wbase w x.ws j hA hslot]; xsep hm
      ·
        xend
        have hkw : x.ws.getD (2 * j) 0#64 = ky := (by assumption : wKey x.ws j = ky)
        have hgw : BitVec.setWidth 32 (x.ws.getD (2 * j + 1) 0#64) = x.gen := (by assumption : wGen x.ws j = x.gen)
        rw [hkey] at hkw
        have hlive := memo_hit hmemo (slotOf_lt (keyOf t)) (key := keyOf t)
          (by show x.ws.getD (2 * slotIx t) 0#64 = keyOf t; rw [hj]; exact hkw)
          (by show (x.ws.getD (2 * slotIx t + 1) 0#64).setWidth 32 = x.gen; rw [hj]; exact hgw)
        have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st =
            some ((wRes x.ws (kslot absWalkKind (slotOf (keyOf t)))).toNat, x.st) :=
          hlive (hOf t) (cOf t) hh32t hc16 rfl
        have hres : (BitVec.setWidth 64 (wRes x.ws j)).toNat =
            (wRes x.ws (kslot absWalkKind (slotOf (keyOf t)))).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (wRes x.ws j).isLt; omega), ← hj]; rfl
        refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws x.pw
            ⟨by rw [hres]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
              fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hk32.2.plc⟩)))) ?_
        rw [← hsp]
        simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
        rw [← h14, ← h15]
        rw [slot_cells_at x.wbase w x.ws j hA hslot]
        exact hm

end ConLecheX86.F2.Prove.Walk.CtxGo
