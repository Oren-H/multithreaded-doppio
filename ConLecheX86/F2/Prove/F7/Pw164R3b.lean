import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.Env.FactsLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Word and address facts -/

theorem slow_sw_fld (v : BitVec 64) (k n : Nat) :
    (v >>> k).setWidth n = BitVec.ofNat n (Store.fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Store.fld,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem slow_fld_lt (v : BitVec 64) (k n : Nat) : Store.fld v k n < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

theorem slow_zx32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem slow_bv_of_toNat {r : BitVec 64} {c : Nat} (hr : r.toNat = c) : r = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hr, Nat.mod_eq_of_lt r.isLt]

theorem slow_toNat_ofNat {c : Nat} (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem slow_ofNat_ne {n v c : Nat} (h : (BitVec.ofNat n v == BitVec.ofNat n c) = false) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v ≠ c := by
  intro he; subst he; simp at h

theorem slow_ofNat_eq {n v c : Nat} (h : BitVec.ofNat n v = BitVec.ofNat n c) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this
  exact this

theorem slow_wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : MemRd (Satisfies P) a w v) (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := k hr

theorem slow_rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w
      (BitVec.ofNat w.bits (Store.fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [slow_sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

theorem slow_rd_fld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length)
    (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (Store.fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := slow_rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

theorem slow_rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N)
    (hr : r = a + BitVec.ofNat 64 (8 * o)) (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) :
    RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

theorem slow_rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N)
    (hr : r = a + BitVec.ofNat 64 (8 * o)) (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := slow_rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

theorem slow_any_here {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem slow_any_skip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact slow_any_here

theorem slow_any_last {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem slow_any_chain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact slow_any_here

/-- A word list inside the environment's cells, out of an assertion that holds them. -/
theorem slow_env_words {P F A : SepProp} {S : BitVec 64} {e : EnvImg} (hP : P ⊢ EnvCells S e ∗ F)
    (hE : EnvCells S e ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap :=
  slow_any_chain (SepProp.entails_trans hP slow_any_here) hE

/-- **Where a CREC lies**: in ENV or in the overlay's record area, one word list `ws` at `base`. -/
theorem slow_crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {R base : BitVec 64} (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact slow_any_here | exact slow_any_last | apply slow_any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, Nat.le_of_lt hr.rb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact slow_any_here | exact slow_any_last | apply slow_any_skip)

/-- One stack word peeled off the top of the area below `r`. -/
theorem slow_peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e4]

theorem slow_ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {l : List Handle}
    (hn : st.viewLs? h = some l) :
    h + 3 < img.us.length ∧ u64At img.us (h + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  have hnode := ConLecheX86.Link.node?_of_viewLs hn
  have hspan := p4_node_span hok hnode
  obtain ⟨ent, he, hen⟩ := node?_eq_some hnode
  have hfit := hok.wf.fits h ent he
  rw [hen] at hfit
  have hlt : l.length < 2 ^ 32 := by simpa [Node.fits] using hfit
  have hf := (hok.arena.node h ent he).2
  rw [hen] at hf
  refine ⟨?_, hf.1, hlt⟩
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Bool.false_eq_true, ite_false, Node.words]; omega
  simp only [handle_eq] at hspan ⊢
  omega

/-! ## The region -/

section Region

variable [XHost] (W : KView)

set_option maxHeartbeats 8000000 in
/-- **`prop_pw__const_slow`**: `env_find c`; none goes to `.ret0`; a record has its level-parameter count
compared with the node's level list length (unequal: `.ret0`), then its type goes to `.tsp` in the OUTER mode,
at the fuel the call left. The assertion `P` is the region's own, from which `HotMem` follows. -/
theorem r_constSlow {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat) (hnd : 256 ≤ nd)
    (hfd : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (h c us : Handle) (φc : Nat) (s : MachineData)
    (hhot : Hot W nd x t φc s) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh32 : h < 2 ^ 32)
    (hv : x.σ.store.viewE? h = some (.const c us))
    (hinv : Goal (ConLecheX86.F2.Prove.F7.KView.withEnv W) x = (headProofPWLH x.fe h >>= tailP) x.σ)
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    {P : SepProp} (hP : ∀ m, m ⊨ P → m ⊨ HotMem W x R ra t φc) :
    wpS ⸨prog|
      pushq %rdi
      movl %ecx, %edi
      callq env_find
      popq %rdi
      testq %rax, %rax
      jne prop_pw__const_found⸩
      (fun s' => Runs (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 +
          List.length b4 + List.length b5 + List.length b6 + List.length b7 + List.length b8 +
          List.length b9)) s'
        ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) (9 * ph + 8 * h)))
      (fun a s' => Runs a s' ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) (9 * ph + 8 * h)))
      s (SepProp.Satisfies P) := by
  refine wpS_conseq hP ?_
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  obtain ⟨hcl, husl, ⟨vc, hvc⟩, hlsS⟩ := p4_const_kids hrep.1.wf hv
  obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.1 hlsS
  have hlf := live_facts2 hrep.1 hv
  have hpk : u64At x.x.img.us (h + 2) = pack c us := hlf.2.1
  have hh1 : 1 ≤ h := Nat.le_of_succ_le hlf.2.2.1
  have hspan : h + 4 ≤ x.x.img.us.length :=
    viewE_span_w hrep.1 hv (by simp [Node.units, Node.small, Node.words])
  have hc32 : c < 2 ^ 32 := by simp only [handle_eq] at hcl hh32 ⊢; omega
  have hus32 : us < 2 ^ 32 := by simp only [handle_eq] at husl hh32 ⊢; omega
  obtain ⟨husw, huspk, hus32'⟩ := slow_ls_word hrep.1 hlus
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have h14t : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15t : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have h14' : s.regs.r14.toBitVec = x.S := hS'.symm
  have h15' : s.regs.r15.toBitVec = x.B := hB'.symm
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hsprsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsprsp]; omega
  have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsprsp]; omega
  have halt : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsprsp]; exact hal
  have hareas : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsprsp]; exact harea
  obtain ⟨hsr, hsw⟩ := hareas.guard (slack := 8) (by omega)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hareac : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have hb := hareas.below (n := 16) h16
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at hb
  have halc : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by rw [hr8]; omega
  have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by rw [hr8]; omega
  have hφ64 : φc < 2 ^ 64 := by
    have hft := hφt
    unfold fuelTop at hft
    omega
  simp only [handle_eq] at hdi hh32 hspan husw hc32 hus32
  have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by omega
  have hsi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = us :=
    ldPkHiU hdi hpk hc32 hus32
  have hcrd : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = c := by
    rw [hcx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  rw [← hsp, slow_peel8 h8]
  xrun hk
  refine wpS_callEnvFind W (F := ?F) (by xtgt) hfd x x.x x.σ φc emp c ?hmem ?h14a ?h15a ?hrdia
    ⟨vc, hvc⟩ hrep hφ64 hacc hareac hlo8 halc ?hdfa ?hret ?hend
  case hmem =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    simp only [hS', hB']
    xent
  case h14a => exact h14'
  case h15a => exact h15'
  case hrdia => first | exact hcrd | (show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = c; exact hcrd)
  case hdfa => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg'
      (by rw [callEntry_r14]; exact h14t) (by rw [callEntry_r15]; exact h15t) hkept (end_any hm' (by xent))))
  case hret =>
  intro s1 φ1 hφ1 hans hdi1 h91 h101 h111
  have hφ1' : φ1 ≤ x.φ := Nat.le_trans hφ1 hφc
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  simp only [hS', hB']
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
      = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
  cases hfc : x.fe.findV x.σ.store c with
  | none =>
    simp only [FindAns, hfc, afterCall] at hans
    xrun hk stops ["prop_pw__const_found"]
    case ht =>
      exfalso
      have hnz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      rw [hans.1] at hnz
      simp at hnz
    xcut (.ret0 φ1)
    · exact ⟨⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
        by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφ1'⟩,
        hinv.trans ((bind_run (hp_const_none hv hfc)).trans tailP_none)⟩
    · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
      simp only [hS', hB']
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      rw [← hsp, slow_peel8 h8]
      xsep hm
    · simp only [ph]; omega
  | some ciF2 =>
    simp only [FindAns, hfc, afterCall] at hans
    have hraz := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans
    obtain ⟨ws1, lim1, o1, hR1, hc1, hlim1, hw1, hg1, hE1⟩ := slow_crec_split hans hrep.2.2.1.1 hacc.2.2.1
    obtain ⟨hb6, -, hlist, htype, -⟩ := hc1
    have hlist' : ListAt ws1 lim1 (Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) ciF2.cv.lps := hlist
    have htype' : Store.fld (ws1.getD (o1 + 2) 0#64) (8 * 0) 32 = ciF2.cv.type := htype
    have hT32 : ciF2.cv.type < 2 ^ 32 := htype' ▸ slow_fld_lt _ _ _
    simp only [handle_eq] at hT32
    have hpo : Store.fld (ws1.getD (o1 + 1) 0#64) 32 32 < ws1.length := by
      have h1 := hlist'.1
      simp only [listWords] at h1
      omega
    have hlpsn : Store.fld (ws1.getD (Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32
        = ciF2.cv.lps.length := by simpa [u32At] using hlist'.2.1
    have hlpsl : ciF2.cv.lps.length < 2 ^ 32 := hlpsn ▸ slow_fld_lt _ _ _
    have hlsn : x.σ.store.lsLen? us = some lus.length := by simp [Store.lsLen?, hlus]
    have haddr2 : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
        (Store.fld (ws1.getD (o1 + 1) 0#64) (8 * 4) 32)) * 8#64
          = s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) := by
      congr 1
      apply BitVec.eq_of_toNat_eq
      have := slow_fld_lt (ws1.getD (o1 + 1) 0#64) 32 32
      simp only [Nat.reduceMul, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hrd1 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 :=
      slow_rdok_fld hw1 hR1 (by omega) (by omega)
    have hrd2 : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
        (Store.fld (ws1.getD (o1 + 1) 0#64) (8 * 4) 32)) * 8#64) 4 :=
      slow_rdok_fld0 (o := Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) hw1 haddr2 (by omega) (by omega)
    have hrd5 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 16) 4 :=
      slow_rdok_fld hw1 hR1 (by omega) (by omega)
    xrun hk
    refine slow_wpS_rd (slow_rd_fld (j := 1) (b := 4) (c := 12) (w := .W32)
      (slow_env_words (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) hR1 rfl (by decide) (by omega))
      (fun hm1 => ?_)
    refine slow_wpS_rd (slow_rd_fld0 (w := .W32)
      (slow_env_words (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) haddr2 hpo (by decide))
      (fun hm2 => ?_)
    refine slow_wpS_rd (slow_rd_fld (j := 2) (b := 0) (c := 16) (w := .W32)
      (slow_env_words (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) hR1 rfl (by decide) (by omega))
      (fun hm5 => ?_)
    have hrcx : BitVec.setWidth 64 (BitVec.ofNat 32
        (Store.fld (ws1.getD (Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32))
          = BitVec.ofNat 64 ciF2.cv.lps.length := by
      rw [hlpsn]; exact slow_bv_of_toNat (slow_zx32 hlpsl)
    have hus64 : (BitVec.ofNat 64 us).toNat = us := slow_toNat_ofNat (by omega)
    have hlsb : (BitVec.ofNat 64 us).toNat + 2 + 1 < x.x.img.us.length := by rw [hus64]; omega
    have hHot : ∀ s' : MachineData, s'.regs.rsp = t.regs.rsp → s'.df = false → Kept t s' →
        Kraken.X64.SysV.SavedRegs t s' → Hot W nd x t φ1 s' := fun s' e1 e2 e3 e4 =>
      ⟨e1, e2, e3, e4, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφ1'⟩
    xrun hk
    try rw [hrcx, slow_bv_of_toNat hsi]
    xrun hk
    case ht =>
      have hne0 : (BitVec.setWidth 64 (BitVec.ofNat 32
          (Store.fld (ws1.getD (Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32))
          == u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
            + 2)) = false := by
        assumption
      rw [hrcx, hsi, huspk] at hne0
      have hne : lus.length ≠ ciF2.cv.lps.length :=
        fun he => (slow_ofNat_ne hne0 (by omega) (by omega)) he.symm
      xcut (.r0 φ1)
      · exact ⟨⟨hHot _ hsp (by first | rfl | exact hdf) (by first | exact hkept | assumption)
          (by first | exact hsaved | assumption),
          hinv.trans ((bind_run (hp_const_len hv hfc hlsn hne)).trans tailP_none)⟩,
          key_of_run (zext32 hdi hh32) hh32 hv ((run_const hv).trans hinv.symm)⟩
      · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
        simp only [hS', hB']
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
            = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
        rw [← hsp, slow_peel8 h8]
        xsep hm
      · simp only [ph]; omega
    have heq0 : BitVec.setWidth 64 (BitVec.ofNat 32
        (Store.fld (ws1.getD (Store.fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32))
        = u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
          + 2) := by
      assumption
    rw [hrcx, hsi, huspk] at heq0
    have hlen : lus.length = ciF2.cv.lps.length :=
      (slow_ofNat_eq heq0 (by omega) (by omega)).symm
    have hlsn' : x.σ.store.lsLen? us = some ciF2.cv.lps.length := hlen ▸ hlsn
    have hlive : LiveE x.σ.store ciF2.cv.type := hrep.2.2.1.types.live hfc
    have hdiT : (BitVec.setWidth 64 (BitVec.ofNat 32
        (Store.fld (ws1.getD (o1 + 2) 0#64) (8 * 0) 32))).toNat = ciF2.cv.type :=
      (slow_zx32 (slow_fld_lt _ _ _)).trans htype'
    have hout : ∀ r : BitVec 64, r.toNat = h → OutOK x.fe x.σ x.a.e (.outer ciF2.cv.lps us) r := by
      intro r hr
      unfold OutOK ConstOK
      exact ⟨h, hr, ⟨c, ciF2, hh1, hh32, hv, ⟨vc, hvc⟩, hfc, rfl, ⟨lus, hlus, hlen.symm⟩⟩,
        (run_const hv).trans hinv.symm⟩
    try xrun hk
    xcut (.tsp ciF2.cv.type (.outer ciF2.cv.lps us) φ1)
    · exact ⟨hHot _ hsp (by first | rfl | exact hdf) (by first | exact hkept | assumption)
        (by first | exact hsaved | assumption), hdiT, hlive, hout _ (zext32 hdi hh32),
        hinv.trans ((bind_congr (hp_const hv hfc hlsn')).trans (bind_assoc_run _ _ _))⟩
    · simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
      simp only [hS', hB']
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      rw [← hsp, slow_peel8 h8]
      xsep hm
    · simp only [ph]; omega

end Region

end ConLecheX86.F2.Prove.F7.Pw164
