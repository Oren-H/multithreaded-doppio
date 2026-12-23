import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Pw164R7
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model's class step, as `rfl` equations -/

/-- `pwOfDatumHF2` on a level datum, written out. -/
theorem pwOfDatum_lvl (u : Handle) (subs : List (List Handle × List Handle)) :
    pwOfDatumHF2 (.lvl u subs) =
      (decLH u >>= fun lv =>
        if PropWhen.isClass2 (Level.zeronessOf lv) then
          (substAllLHF2 subs u >>= fun u' => decLH u' >>= fun l' => pure (Level.zeronessOf l'))
        else pure (Level.zeronessOf lv)) := rfl

theorem substAll_nil (u : Handle) : substAllLHF2 [] u = pure u := rfl

theorem substAll_cons (ks vs : List Handle) (rest : List (List Handle × List Handle)) (u : Handle) :
    substAllLHF2 ((ks, vs) :: rest) u = (Red.substLHF2 ks vs u >>= fun u' => substAllLHF2 rest u') := rfl

/-! ## The substitution list of a class-2 datum -/

/-- **The class step on a datum of class 2**: the substitutions run, then the class of the result. -/
theorem pwOfDatum_c2 {σ : RState} {u : Handle} {l : Level} {subs : List (List Handle × List Handle)}
    (hd : σ.store.decodeL u = some l) (h2 : PropWhen.isClass2 (Level.zeronessOf l) = true) :
    pwOfDatumHF2 (.lvl u subs) σ =
      (substAllLHF2 subs u >>= fun u' => decLH u' >>= fun l' => pure (Level.zeronessOf l')) σ := by
  rw [pwOfDatum_lvl, bind_run (decLH_run hd), h2]
  first | rfl | simp

/-- **`prop_pw__c2`'s invariant as a run of the substitution list.** The continuation `A` (the mode's answer)
stays abstract on purpose: matched against the cut's invariant it is a first-order match, so the two `match md`
arms of the two files never have to be unfolded against each other. -/
theorem c2_goal {σ : RState} {u : Handle} {l : Level} {subs : List (List Handle × List Handle)}
    {β : Type} (A : PropWhen → RM β) (hd : σ.store.decodeL u = some l)
    (h2 : PropWhen.isClass2 (Level.zeronessOf l) = true) :
    (pwOfDatumHF2 (.lvl u subs) >>= A) σ =
      (substAllLHF2 subs u >>= fun u' =>
        (decLH u' >>= fun l' => pure (Level.zeronessOf l')) >>= A) σ := by
  rw [bind_congr (pwOfDatum_c2 hd h2), bind_assoc_run]

/-- **One substitution step**: `prop_pw_lsub` ran the head pair; the rest runs at the state it left. The list
equation is a hypothesis so that nothing has to be rewritten inside the cut's invariant. -/
theorem c2_subst_step {σ σ' : RState} {u u' : Handle} {ks vs : List Handle}
    {subs rest : List (List Handle × List Handle)} {β : Type} (F : Handle → RM β)
    (hsubs : subs = (ks, vs) :: rest) (hs : Red.substLHF2 ks vs u σ = .ok (u', σ')) :
    (substAllLHF2 subs u >>= F) σ = (substAllLHF2 rest u' >>= F) σ' := by
  subst hsubs
  rw [substAll_cons, bind_assoc_run, bind_run hs]

/-- **The last step**: no substitution is left and the level decodes, so the answer is settled. -/
theorem c2_last {σ : RState} {u : Handle} {l : Level} {β : Type} (A : PropWhen → RM β)
    (hd : σ.store.decodeL u = some l) :
    (substAllLHF2 [] u >>= fun u' =>
        (decLH u' >>= fun l' => pure (Level.zeronessOf l')) >>= A) σ = A (Level.zeronessOf l) σ := by
  rw [substAll_nil, bind_run (pure_run (σ := σ) u), bind_assoc_run, bind_run (decLH_run hd),
    bind_run (pure_run (σ := σ) (Level.zeronessOf l))]

theorem findV_keep {st st' : Store} {fe : EnvV} {img img' : StoreImg2} {e e' : EnvImg}
    (h : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (h' : ConLecheX86.F2.Prove.Env.EnvRep st' fe img' e') {n : Handle} {v : NodeN} {ci : CInfoH}
    (hn : st.node? n = some (.n v)) (hf : fe.findV st n = some ci) :
    fe.findV st' n = some ci := by
  have hf' : (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none)) = some ci := hf
  show (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none)) = some ci
  cases hov : fe.ovl.find? (fun c => c.cv.name == n) with
  | some c =>
    rw [hov] at hf'
    exact hf'
  | none =>
    rw [hov] at hf'
    cases hk : st.declOf n with
    | zero =>
      rw [hk] at hf'
      first
      | exact Option.noConfusion hf'
      | exact absurd hf' (by simp)
      | simp at hf'
    | succ j =>
      rw [hk] at hf'
      have hname : ci.cv.name = n := h.name n v j ci hn hk hf'
      have hd' : st'.declOf n = j + 1 := by rw [← hname]; exact h'.own_decl j ci hf'
      rw [hd']
      exact hf'

/-! ## The regions -/

section Regions

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000

theorem r_res_pw7 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (ee : Handle) (inn : Option (List Handle × Handle)) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.res ee inn md φc) := by
  xenter hk
  obtain ⟨hhot, hsi, hlive, hout, hin, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have hh32 : ee < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : ee + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hlt : ee < x.x.img.us.length := by simp only [handle_eq] at hspan ⊢; omega
  have hdlt : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by
    simp only [handle_eq] at hsi hlt ⊢; omega
  have htag8 : (BitVec.setWidth 8 (x.x.img.us.getD ee 0#32)).toNat = tagOf (.e v) := viewE_tag8 hrep.1 hv
  have hassoc : Goal (KView.withEnv W) x
      = (residualLH (some ee) >>= fun o => ikM inn o >>= HK md) x.σ :=
    hinv.trans (bind_assoc_run _ _ _)
  simp only [handle_eq] at hsi hh32 hlt
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hne : (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)
        == 3#8) = false := by assumption
    rw [hsi] at hne
    have hns : ∀ w, v ≠ .sort w := by
      rintro w rfl
      have h3 : BitVec.setWidth 8 (x.x.img.us.getD ee 0#32) = 3#8 :=
        BitVec.eq_of_toNat_eq (by rw [htag8]; rfl)
      rw [h3] at hne
      simp at hne
    have hnone : Goal (KView.withEnv W) x = .ok (none, x.σ) := by
      rw [hassoc, bind_run (res_other hv hns), bind_run (ikM_none inn)]
      exact HK_none md
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      exact ⟨hhot, hnone⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32) = 3#8 := by
      assumption
    rw [hsi] at heq
    rw [heq] at htag8
    obtain ⟨uu, rfl⟩ : ∃ uu, v = .sort uu := by
      cases v <;> simp [tagOf] at htag8 ⊢
    xcut (.resSort ee uu inn md φc)
    · refine ⟨hhot, hsi, hv, hout, hin, ?_⟩
      rw [hassoc]
      exact bind_run (res_sort_run hv)
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

/-- **`prop_pw__c1`**: a datum whose class is `ifAllZero []`; `shrq $32, %r8` tests the proj mode, which
answers `none` (code 0), and every other mode answers the datum (code 2, `pw.isProp = true`). The base's
own table: `Pw164Base` now gives `prop_pw__c1` the measure `1`, above the `0` of `prop_pw__ret0`. -/
theorem r_c1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (pw : PropWhen) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.c1 pw md φc) := by
  xenter hk
  obtain ⟨hhot, hc2, hnev, hprop, hout, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨hsr, hsw⟩ := ret_cell7 (r' := s.regs.rsp.toBitVec) harea (by rw [hsp])
  have hcode : pwCode (some pw) = 2 := by
    show (if pw.isProp then 2 else 1) = 2
    rw [hprop]
    first | rfl | decide
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← hsp]
  xrun hk
  ·
    have hne : (s.regs.r8.toBitVec >>> 32 == 0#64) = false := by assumption
    have hprojm : md = .proj := by
      cases md with
      | plain =>
        exfalso
        have h0 : s.regs.r8.toBitVec = 0#64 := hout
        rw [h0] at hne
        simp at hne
      | proj => rfl
      | outer lps us =>
        exfalso
        obtain ⟨h, hh, ⟨c, ci, hpos, hlt, -⟩, -⟩ := hout
        simp only [handle_eq] at hh hlt
        rw [shr32_zero (by omega)] at hne
        simp at hne
    subst hprojm
    have hnone : Goal (KView.withEnv W) x = .ok (none, x.σ) := hinv
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      exact ⟨hhot, hnone⟩
    · simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hsp]
      xsep hm
  ·
    have heq : s.regs.r8.toBitVec >>> 32 = 0#64 := by assumption
    have hnproj : md ≠ .proj := by
      rintro rfl
      have h0 : s.regs.r8.toBitVec = BitVec.ofNat 64 4294967296 := hout
      rw [h0] at heq
      simp at heq
    have hsome : Goal (KView.withEnv W) x = .ok (some pw, x.σ) := by
      rw [hinv]
      cases md with
      | plain => rfl
      | proj => exact absurd rfl hnproj
      | outer lps us => rfl
    xcut (.out (some pw) x.σ φc)
    · exact ⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
        by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, Store.Ext.refl _, hφc,
        hsome, by first | (rw [hcode]; rfl) | (rw [hcode]; decide) | simp [hcode], OutOK.key hout⟩
    · refine ⟨x.x, ⟨hrep, hacc, KGeom.refl _, fun _ _ _ => rfl⟩, ?_⟩
      simp only [OutMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← hsp]
      xsep hm

omit [XHost] in
/-- The memory at `prop_pw__c2_ret`'s jump to `prop_pw__out`: the three popped callee-saved words go back to the stack
area, and the return cell stays a cell. -/
theorem out_mem {m : DataMem} {b lo ra v1 v2 v3 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ (b ↦₆₄ v3) ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [ConLecheX86.Prove.F7.frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-- The memory at `prop_pw__c2_ret`'s jump to `prop_pw__out`, as the cut `.out` asks it (`OutMem`), from the
assertion the class-2 path ends with (`b` the stack pointer the pushes left, `b + 24 = t.regs.rsp`). -/
theorem c2_out_mem {x : KArgs (KView.withEnv W) HE} {R : SepProp} {ra : Int64} {t : MachineData}
    {x' : KImg (KView.withEnv W)} {φ' : Nat} {b v1 v2 v3 : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64)
    (h24 : x.lo.toNat + 24 ≤ (b + 24#64).toNat) {P : SepProp} {m : DataMem} (hm : m ⊨ P)
    (hP : P ⊢ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗
      (b ↦₆₄ v3) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    m ⊨ OutMem W x R ra t x' φ' := by
  unfold OutMem
  rw [hb]
  exact out_mem h24 (SepProp.Satisfies.mono hP hm)

theorem c2_tail {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) {nd n : Nat}
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    {x : KArgs (KView.withEnv W) HE} {R P : SepProp} {ra : Int64} {t s : MachineData}
    (proj : Bool) (x0 : KImg (KView.withEnv W)) (σ0 : RState) (φ0 : Nat) (u0 : Handle) (l0 : Level)
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64) (hdf : s.df = false) (hkept : Kept t s)
    (h13 : s.regs.r13 = t.regs.r13) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hS : t.regs.r14.toBitVec = x.S) (hB : t.regs.r15.toBitVec = x.B)
    (hbx : s.regs.rbx.toBitVec.toNat = u0) (hu32 : u0 < 2 ^ 32)
    (hbpT : proj = true → s.regs.rbp.toBitVec >>> 32 ≠ 0#64)
    (hbpF : proj = false → s.regs.rbp.toBitVec >>> 32 = 0#64)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (h24 : x.lo.toNat + 24 ≤ (s.regs.rsp.toBitVec + 24#64).toNat)
    (harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64))
    (hsr : X86WP.RdOK s.regs.rsp.toBitVec 32)
    (hlim : x.lo.toNat + cStackSlack ≤ x.lim.toNat)
    (hdec : σ0.store.decodeL u0 = some l0) (hrep : KRep (KView.withEnv W) x.fe x0 σ0)
    (hacc : KAcc (KView.withEnv W) x.S x.B x0) (hgeo : KGeom (KView.withEnv W) x.x x0)
    (hext : x.σ.store.Ext σ0.store) (hφ : φ0 ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ0.store x.x.img x0.img)
    (hgT : proj = true → Goal (KView.withEnv W) x =
      .ok ((if (Level.zeronessOf l0).isNever then some (Level.zeronessOf l0) else none), σ0))
    (hgF : proj = false → Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l0), σ0))
    (hP : P ⊢ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
      (KCells (KView.withEnv W) x.S x.B x0 ∗ KnotWords x.S x.lim φ0 x.e ∗ emp ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
    (hn : 0 < n) (halT : t.regs.rsp.toBitVec.toNat % 16 = 8) (hneed : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat)
    (hareaT : StackArea x.lo t.regs.rsp.toBitVec) (hφt : x.φ ≤ fuelTop)
    (hrep0 : KRep (KView.withEnv W) x.fe x.x x.σ) (hkey : OutKey x.fe x.σ x.a.e s.regs.rbp.toBitVec) :
    ExitS (fun a s' => Runs a s' ((cuts W nd x t R ra).Tgt ((propPwC W nd).Outcome 0 x R ra t) n))
      (Kraken.Labels.label! "prop_pw__c2_cls") s (SepProp.Satisfies P) := by
  xrun hk
  refine wpS_callZeroness _ (F := ?Fz) (by xtgt) hz x x0 σ0 φ0 emp u0 l0
    ?hmemz ?h14z ?h15z ?hrdiz hdec hrep.1 hlim hacc ?hareaz ?hlo8z ?halz ?hdfz ?hretz ?hendz
  case hmemz =>
    refine SepProp.entails_trans hP ?_
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent
  case h14z => rw [h14]; exact hS
  case h15z => rw [h15]; exact hB
  case hrdiz =>
    rw [zext32 hbx hu32]
    simp only [handle_eq] at hu32 ⊢
    omega
  case hareaz => exact harea
  case hlo8z => exact hlo8
  case halz => exact hal
  case hdfz => first | rfl | exact hdf
  case hendz =>
    intro ra' a' s'' hg' hm'
    exact Runs.done (Or.inl (pw_end W hg' h14 h15 hkept
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hretz =>
    intro s' hrax
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    cases hpj : proj
    ·
      have hb0 := hbpF hpj
      have hgoal := hgF hpj
      rcases zclass_cases l0 with ⟨hzc, hpw⟩ | ⟨hzc, hpw⟩ | ⟨hzc, hc2⟩ <;> rw [hzc] at hrax
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 0 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hrax']; rfl
        have hprop : (Level.zeronessOf l0).isProp = false := by rw [hpw]; rfl
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (s.regs.rbp.toBitVec >>> 32 == 0#64) = false := by assumption;
             rw [hb0] at ha; exact absurd ha (by decide))))
        xcut (.out (some (Level.zeronessOf l0)) σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode, hprop]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 1 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by rw [hrax']; rfl
        have hprop : (Level.zeronessOf l0).isProp = true := by rw [hpw]; rfl
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (s.regs.rbp.toBitVec >>> 32 == 0#64) = false := by assumption;
             rw [hb0] at ha; exact absurd ha (by decide))))
        xcut (.out (some (Level.zeronessOf l0)) σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode, hprop]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 2 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 2#32 := by rw [hrax']; rfl
        have hprop : (Level.zeronessOf l0).isProp = false := isProp_of_class2 hc2
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (s.regs.rbp.toBitVec >>> 32 == 0#64) = false := by assumption;
             rw [hb0] at ha; exact absurd ha (by decide))))
        xcut (.out (some (Level.zeronessOf l0)) σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode, hprop]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn
    ·
      have hb1 := hbpT hpj
      have hgoal0 := hgT hpj
      rcases zclass_cases l0 with ⟨hzc, hpw⟩ | ⟨hzc, hpw⟩ | ⟨hzc, hc2⟩ <;> rw [hzc] at hrax
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 0 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hrax']; rfl
        have hnv : (Level.zeronessOf l0).isNever = true := by rw [hpw]; rfl
        have hprop : (Level.zeronessOf l0).isProp = false := by rw [hpw]; rfl
        have hgoal : Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l0), σ0) := by
          first
          | (rw [hgoal0, hnv]; rfl)
          | (simp only [hnv, if_true] at hgoal0; exact hgoal0)
          | (simp [hnv] at hgoal0; exact hgoal0)
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : s.regs.rbp.toBitVec >>> 32 = 0#64 := by assumption;
             exact absurd ha hb1)))
        xcut (.out (some (Level.zeronessOf l0)) σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode, hprop]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 1 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by rw [hrax']; rfl
        have hnv : (Level.zeronessOf l0).isNever = false := by rw [hpw]; rfl
        have hgoal : Goal (KView.withEnv W) x = .ok (none, σ0) := by
          first
          | (rw [hgoal0, hnv]; rfl)
          | (simp only [hnv, Bool.false_eq_true, if_false] at hgoal0; exact hgoal0)
          | (simp [hnv] at hgoal0; exact hgoal0)
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : s.regs.rbp.toBitVec >>> 32 = 0#64 := by assumption;
             exact absurd ha hb1)))
        xcut (.out none σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn
      ·
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 2 := hrax
        have hlo32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 2#32 := by rw [hrax']; rfl
        have hnv : (Level.zeronessOf l0).isNever = false := isNever_of_class2 hc2
        have hgoal : Goal (KView.withEnv W) x = .ok (none, σ0) := by
          first
          | (rw [hgoal0, hnv]; rfl)
          | (simp only [hnv, Bool.false_eq_true, if_false] at hgoal0; exact hgoal0)
          | (simp [hnv] at hgoal0; exact hgoal0)
        xrun hk
        all_goals (try xacc)
        all_goals (try (first
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 1#32) = false := by assumption;
             rw [hlo32] at ha; exact absurd ha (by decide))
          | (exfalso; have ha : s.regs.rbp.toBitVec >>> 32 = 0#64 := by assumption;
             exact absurd ha hb1)))
        xcut (.out none σ0 φ0)
        · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
            by first | exact hkept | exact ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, h13, h14, h15⟩, hS, hB, halT, hneed,
            hareaT, hlim, hφt, hrep0, hext, hφ, hgoal, by simp only [pwCode]; first | rfl | decide,
            by first | exact hkey | simpa using hkey⟩
        · refine ⟨x0, ⟨hrep, hacc, hgeo, hext_pk⟩, c2_out_mem W (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec) (v3 := t.regs.r12.toBitVec) hsp h24 (by assumption) ?_⟩
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        · first | omega | (simp only [ph]; omega) | (simp; omega) | exact hn

/-- **`prop_pw__c2`**: the class-2 path. Three callee-saved words are pushed, the inner substitution runs
when `r9 ≠ 0` and the outer one when the low half of `r8` is not zero (`prop_pw_lsub` each time, the model's
`Red.substLH`), then `lvl_zeroness` of the substituted level, and the code 0/1/2 with the proj filter.

Everything the region needs comes out of `PreC2` and of `ConstOK`: the datum's class and
`subs = subsOf x.σ inn md` are its last two conjuncts, and each substitution's length equality
(`lps.length = vs.length`, what `prop_pw_lsub`'s `LsubA.xf` asks) is `ConstOK`'s last conjunct. `hnd` is what
`wpS_callKF` asks at the `prop_pw_lsub` call (`lsubC`'s need `ndS + 32`, 8 for the return cell, 24 for the
three pushes). -/
theorem r_c2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd ndS : Nat) (hnd : ndS + 64 ≤ nd)
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (hls : (ConLecheX86.F2.Prove.F7.PropPw.lsubC W ndS).Meets 0 (Kraken.Labels.label! "prop_pw_lsub"))
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : Handle) (subs : List (List Handle × List Handle)) (md : Mode)
    (inn : Option (List Handle × Handle)) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.c2 u subs md inn φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hu32, hdu, hout, hin, hinv, hcls, hsubs⟩ := hpre
  have hkey0 := OutOK.key hout
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hdu
  have hc2 := hcls l hl
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 :=
    ConLecheX86.Prove.F7.FormerSortLoop.sub24_toNat (by rw [hsp]; omega)
  have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [hr24, hsp]; omega
  have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by rw [hr24, hsp]; omega
  have harea24 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have hb := harea.below (n := 32) (by omega)
    rw [hsp]
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = t.regs.rsp.toBitVec - 24#64 - 8#64 from by bv_omega] at hb
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  have hsw' : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := by rw [hsp]; exact hsw
  have hsr' : RdOK (s.regs.rsp.toBitVec - 24#64) 32 := by rw [hsp]; exact hsr
  rw [← hsp, memRegion_split_below (n := 24) (by rw [hsp]; omega)]
  xrun hk
  all_goals (try xacc)
  ·
    have h9 : (BitVec.setWidth 32 s.regs.r9.toBitVec == 0#32) = false := by assumption
    obtain ⟨lpsI, usI, hinn⟩ : ∃ lps us, inn = some (lps, us) := by
      cases inn with
      | none =>
        exfalso
        have h0 : s.regs.r9.toBitVec = 0#64 := hin
        rw [h0] at h9
        exact absurd h9 (by decide)
      | some p => exact ⟨p.1, p.2, rfl⟩
    subst hinn
    obtain ⟨hI, hIv, c, ci, hIpos, hIlt, hIview, hIname, hIfind, hIlps, hIls⟩ := hin
    obtain ⟨vsI, hvsI, hlenI'⟩ := hIls
    have hlenI : ci.cv.lps.length = vsI.length := by rw [hIlps]; exact hlenI'
    have hgI := hinv.trans (c2_goal _ hl hc2)
    refine wpS_callKF _ (F := ?FI) (by xtgt) hls
      (KArgs.next (KView.withEnv W) x x.x x.σ φc (⟨hI, c, usI, vsI, u, ci⟩ : PropPw.LsubA))
      ?hmemI ?h14I ?h15I ?hregsI trivial ⟨hIfind, hlenI⟩ hrep ?hnI ?htopI hlim ?hneedI hacc trivial
      ?hareaI ?halI ?hdfI ?hretI ?hendI
    case hmemI =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [hr24]
      xent
    case h14I => rw [hsaved.2.2.2.2.1]; exact h14
    case h15I => rw [hsaved.2.2.2.2.2]; exact h15
    case hregsI =>
      exact ⟨zext32 hIv hIlt, zext32 hdi hu32, hIlt, hu32, hIview, hIname, hvsI, hdu,
        lsDecodes hrep.1.wf hvsI⟩
    case hnI => exact Nat.le_trans hφc hφt
    case htopI => exact Nat.le_trans hφc hφt
    case hneedI =>
      have hn' : x.lo.toNat + (ndS + 32) + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
        rw [hr24, hsp]
        omega
      exact hn'
    case hareaI => exact harea24
    case halI => exact hal0
    case hdfI => first | rfl | exact hdf
    case hendI =>
      intro ra' a' s'' hg' hm'
      exact Runs.done (Or.inl (pw_end W hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hretI =>
      intro s1 u1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      have hsub1 : Red.substLHF2 lpsI vsI u x.σ = .ok (u1, σ1) := by rw [← hIlps]; exact hm1
      obtain ⟨nv1, hnv1⟩ := Option.isSome_iff_exists.mp hres1.2
      have hu132 : u1 < 2 ^ 32 :=
        (handle_bounds hrep1.1.wf (ConLecheX86.Link.node?_of_viewL hnv1)).2
      obtain ⟨l1, hl1⟩ := Option.isSome_iff_exists.mp
        (ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hnv1)
      cases md with
      | plain =>
        have hsubsI : subs = (lpsI, vsI) :: [] := by
          rw [hsubs]
          first
          | simp [subsOf, hvsI]
          | (simp only [subsOf, hvsI, Option.getD_some]; rfl)
        have hg1 := hgI.trans (c2_subst_step _ hsubsI hsub1)
        have h8z : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 := by rw [hout]; rfl
        have hgoal1 : Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l1), σ1) :=
          hg1.trans ((c2_last _ hl1).trans (pure_run _))
        xrun hk stops ["prop_pw__c2_cls"]
        all_goals (try xacc)
        refine c2_tail W hk hz false x1 σ1 φ1 u1 l1
          ?hsp2 ?hdf2 ?hkept2 ?h132 ?h142 ?h152 ?hS2 ?hB2 ?hbx2 hu132 ?hbpT2 ?hbpF2 ?hal2 ?hlo82
          ?h242 ?harea2 ?hsr2 hlim hl1 hrep1 (hacc.of_geom hgeo1) hgeo1 hext1 (Nat.le_trans hφ1 hφc) hext1_pk
          ?hgT2 ?hgF2 ?hP2 (by simp only [ph]; omega) hal hneed harea hφt hrep
          (by first | exact hkey0 | simpa using hkey0)
        case hsp2 => rw [← hsp]; bv_omega
        case hdf2 => first | rfl | exact hdf
        case hkept2 => exact hkept
        case h132 => exact hsaved.2.2.2.1
        case h142 => exact hsaved.2.2.2.2.1
        case h152 => exact hsaved.2.2.2.2.2
        case hS2 => exact h14
        case hB2 => exact h15
        case hbx2 => exact zext32 hres1.1 hu132
        case hal2 => exact hal0
        case hlo82 => exact hlo8
        case h242 =>
          rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega, hsp]
          omega
        case harea2 => exact harea24
        case hsr2 => exact hsr'
        case hP2 =>
          rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
            show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
            show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
            show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case hgT2 => intro h; exact absurd h (by decide)
        case hgF2 => intro _; exact hgoal1
        case hbpT2 => intro h; exact absurd h (by decide)
        case hbpF2 => intro _; rw [hout]; decide
      | proj =>
        have hsubsI : subs = (lpsI, vsI) :: [] := by
          rw [hsubs]
          first
          | simp [subsOf, hvsI]
          | (simp only [subsOf, hvsI, Option.getD_some]; rfl)
        have hg1 := hgI.trans (c2_subst_step _ hsubsI hsub1)
        have h8z : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 := by rw [hout]; rfl
        have hgoal1 : Goal (KView.withEnv W) x =
            .ok ((if (Level.zeronessOf l1).isNever then some (Level.zeronessOf l1) else none), σ1) :=
          hg1.trans ((c2_last _ hl1).trans (pure_run _))
        xrun hk stops ["prop_pw__c2_cls"]
        all_goals (try xacc)
        refine c2_tail W hk hz true x1 σ1 φ1 u1 l1
          ?hsp2 ?hdf2 ?hkept2 ?h132 ?h142 ?h152 ?hS2 ?hB2 ?hbx2 hu132 ?hbpT2 ?hbpF2 ?hal2 ?hlo82
          ?h242 ?harea2 ?hsr2 hlim hl1 hrep1 (hacc.of_geom hgeo1) hgeo1 hext1 (Nat.le_trans hφ1 hφc) hext1_pk
          ?hgT2 ?hgF2 ?hP2 (by simp only [ph]; omega) hal hneed harea hφt hrep
          (by first | exact hkey0 | simpa using hkey0)
        case hsp2 => rw [← hsp]; bv_omega
        case hdf2 => first | rfl | exact hdf
        case hkept2 => exact hkept
        case h132 => exact hsaved.2.2.2.1
        case h142 => exact hsaved.2.2.2.2.1
        case h152 => exact hsaved.2.2.2.2.2
        case hS2 => exact h14
        case hB2 => exact h15
        case hbx2 => exact zext32 hres1.1 hu132
        case hal2 => exact hal0
        case hlo82 => exact hlo8
        case h242 =>
          rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega, hsp]
          omega
        case harea2 => exact harea24
        case hsr2 => exact hsr'
        case hP2 =>
          rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
            show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
            show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
            show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
          simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case hgT2 => intro _; exact hgoal1
        case hgF2 => intro h; exact absurd h (by decide)
        case hbpT2 => intro _; rw [hout]; decide
        case hbpF2 => intro h; exact absurd h (by decide)
      | outer lpsO usO =>
        obtain ⟨hO, hOv, hOc, -⟩ := hout
        have h8n : BitVec.setWidth 32 s.regs.r8.toBitVec ≠ 0#32 := constOK_low_ne hOv hOc
        obtain ⟨cO, ciO, hOpos, hOlt, hOview, hOname, hOfind, hOlps, hOls⟩ := hOc
        obtain ⟨vnO, hvnO⟩ := hOname
        obtain ⟨vsO, hvsO, hlenO'⟩ := hOls
        have hlenO : ciO.cv.lps.length = vsO.length := by rw [hOlps]; exact hlenO'
        have h8shr : s.regs.r8.toBitVec >>> 32 = 0#64 := by
          refine shr32_zero ?_
          rw [hOv]
          simp only [handle_eq] at hOlt ⊢
          omega
        have hsubsIO : subs = (lpsI, vsI) :: (lpsO, vsO) :: [] := by
          rw [hsubs]
          first
          | simp [subsOf, hvsI, hvsO]
          | (simp only [subsOf, hvsI, hvsO, Option.getD_some]; rfl)
        have hg1 := hgI.trans (c2_subst_step _ hsubsIO hsub1)
        have hvsO1 : σ1.store.viewLs? usO = some vsO := hext1.viewLs? hvsO
        have hOview1 : σ1.store.viewE? hO = some (.const cO usO) := hext1.viewE? hOview
        have hOfind1 : x.fe.findV σ1.store cO = some ciO :=
          findV_keep hrep.2.2.1.1 hrep1.2.2.1.1 hvnO hOfind
        xrun hk stops ["prop_pw__c2_cls"]
        all_goals (try xacc)
        refine wpS_callKF _ (F := ?FO2) (by xtgt) hls
          (KArgs.next (KView.withEnv W) x x1 σ1 φ1 (⟨hO, cO, usO, vsO, u1, ciO⟩ : PropPw.LsubA))
          ?hmemO2 ?h14O2 ?h15O2 ?hregsO2 trivial ⟨hOfind1, hlenO⟩ hrep1 ?hnO2 ?htopO2 hlim ?hneedO2
          (hacc.of_geom hgeo1) trivial ?hareaO2 ?halO2 ?hdfO2 ?hretO2 ?hendO2
        case hmemO2 =>
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case h14O2 => rw [hsaved.2.2.2.2.1]; exact h14
        case h15O2 => rw [hsaved.2.2.2.2.2]; exact h15
        case hregsO2 =>
          exact ⟨zext32 hOv hOlt, zext32 hres1.1 hu132, hOlt, hu132, hOview1,
            ⟨vnO, hext1.node? hvnO⟩, hvsO1, by rw [hl1]; rfl, lsDecodes hrep1.1.wf hvsO1⟩
        case hnO2 => exact Nat.le_trans hφ1 (Nat.le_trans hφc hφt)
        case htopO2 => exact Nat.le_trans hφ1 (Nat.le_trans hφc hφt)
        case hneedO2 =>
          have hn' : x.lo.toNat + (ndS + 32) + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
            rw [hr24, hsp]
            omega
          exact hn'
        case hareaO2 => exact harea24
        case halO2 => exact hal0
        case hdfO2 => first | rfl | exact hdf
        case hendO2 =>
          intro ra' a' s'' hg' hm'
          refine Runs.done (Or.inl (pw_end W hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept ?_))
          first
          | exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
          | exact any_absorb (any_absorb (any_absorb hm'))
          | exact any_absorb (any_absorb hm')
          | exact any_absorb hm'
          | exact hm'
        case hretO2 =>
          intro s2 u2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          have hsub2 : Red.substLHF2 lpsO vsO u1 σ1 = .ok (u2, σ2) := by rw [← hOlps]; exact hm2
          obtain ⟨nv2, hnv2⟩ := Option.isSome_iff_exists.mp hres2.2
          have hu232 : u2 < 2 ^ 32 :=
            (handle_bounds hrep2.1.wf (ConLecheX86.Link.node?_of_viewL hnv2)).2
          obtain ⟨l2, hl2⟩ := Option.isSome_iff_exists.mp
            (ConLecheX86.Link.decodeL_isSome_of_view hrep2.1.wf hnv2)
          have hsplit2 : ((lpsO, vsO) :: [] : List (List Handle × List Handle)) =
            (lpsO, vsO) :: [] := rfl
          have hg2 := hg1.trans (c2_subst_step _ hsplit2 hsub2)
          have hgoal2 : Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l2), σ2) :=
            hg2.trans ((c2_last _ hl2).trans (pure_run _))
          xrun hk stops ["prop_pw__c2_cls"]
          all_goals (try xacc)
          refine c2_tail W hk hz false x2 σ2 φ2 u2 l2
            ?hsp3 ?hdf3 ?hkept3 ?h133 ?h143 ?h153 ?hS3 ?hB3 ?hbx3 hu232 ?hbpT3 ?hbpF3 ?hal3 ?hlo83
            ?h243 ?harea3 ?hsr3 hlim hl2 hrep2 (hacc.of_geom (hgeo1.trans hgeo2))
            (hgeo1.trans hgeo2) (hext1.trans hext2) (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφc)) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
            ?hgT3 ?hgF3 ?hP3 (by simp only [ph]; omega) hal hneed harea hφt hrep
            (by first | exact hkey0 | simpa using hkey0)
          case hsp3 => rw [← hsp]; bv_omega
          case hdf3 => first | rfl | exact hdf
          case hkept3 => exact hkept
          case h133 => exact hsaved.2.2.2.1
          case h143 => exact hsaved.2.2.2.2.1
          case h153 => exact hsaved.2.2.2.2.2
          case hS3 => exact h14
          case hB3 => exact h15
          case hbx3 => exact zext32 hres2.1 hu232
          case hal3 => exact hal0
          case hlo83 => exact hlo8
          case h243 =>
            rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega, hsp]
            omega
          case harea3 => exact harea24
          case hsr3 => exact hsr'
          case hP3 =>
            rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
              show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
            simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            xent
          case hgT3 => intro h; exact absurd h (by decide)
          case hgF3 => intro _; exact hgoal2
          case hbpT3 => intro h; exact absurd h (by decide)
          case hbpF3 => intro _; exact h8shr
  ·
    have h9z : BitVec.setWidth 32 s.regs.r9.toBitVec = 0#32 := by assumption
    have h8n : BitVec.setWidth 32 s.regs.r8.toBitVec ≠ 0#32 := by
      intro he
      have ha : (BitVec.setWidth 32 s.regs.r8.toBitVec == 0#32) = false := by assumption
      rw [he] at ha
      exact absurd ha (by decide)
    have hinn : inn = none := by
      cases inn with
      | none => rfl
      | some p =>
        obtain ⟨lps, us⟩ := p
        obtain ⟨h, hh, hc⟩ := hin
        exact absurd h9z (constOK_low_ne hh hc)
    obtain ⟨lpsO, usO, hmdo⟩ : ∃ lps us, md = .outer lps us := by
      cases md with
      | plain =>
        exact absurd (by rw [hout]; rfl : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32) h8n
      | proj => exact absurd (by rw [hout]; rfl : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32) h8n
      | outer lps us => exact ⟨lps, us, rfl⟩
    subst hmdo
    obtain ⟨hO, hOv, ⟨c, ci, hOpos, hOlt, hOview, hOname, hOfind, hOlps, hOls⟩, -⟩ := hout
    obtain ⟨vsO, hvsO, hlenO'⟩ := hOls
    have hlenO : ci.cv.lps.length = vsO.length := by rw [hOlps]; exact hlenO'
    have hgI := hinv.trans (c2_goal _ hl hc2)
    have hsubsO : subs = (lpsO, vsO) :: [] := by
      rw [hsubs, hinn]
      first
      | simp [subsOf, hvsO]
      | (simp only [subsOf, hvsO, Option.getD_some]; rfl)
    have h8shr : s.regs.r8.toBitVec >>> 32 = 0#64 := by
      refine shr32_zero ?_
      rw [hOv]
      simp only [handle_eq] at hOlt ⊢
      omega
    refine wpS_callKF _ (F := ?FO) (by xtgt) hls
      (KArgs.next (KView.withEnv W) x x.x x.σ φc (⟨hO, c, usO, vsO, u, ci⟩ : PropPw.LsubA))
      ?hmemO ?h14O ?h15O ?hregsO trivial ⟨hOfind, hlenO⟩ hrep ?hnO ?htopO hlim ?hneedO hacc trivial
      ?hareaO ?halO ?hdfO ?hretO ?hendO
    case hmemO =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [hr24]
      xent
    case h14O => rw [hsaved.2.2.2.2.1]; exact h14
    case h15O => rw [hsaved.2.2.2.2.2]; exact h15
    case hregsO =>
      exact ⟨zext32 hOv hOlt, zext32 hdi hu32, hOlt, hu32, hOview, hOname, hvsO, hdu,
        lsDecodes hrep.1.wf hvsO⟩
    case hnO => exact Nat.le_trans hφc hφt
    case htopO => exact Nat.le_trans hφc hφt
    case hneedO =>
      have hn' : x.lo.toNat + (ndS + 32) + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
        rw [hr24, hsp]
        omega
      exact hn'
    case hareaO => exact harea24
    case halO => exact hal0
    case hdfO => first | rfl | exact hdf
    case hendO =>
      intro ra' a' s'' hg' hm'
      exact Runs.done (Or.inl (pw_end W hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hretO =>
      intro s1 u1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      have hsub1 : Red.substLHF2 lpsO vsO u x.σ = .ok (u1, σ1) := by rw [← hOlps]; exact hm1
      obtain ⟨nv1, hnv1⟩ := Option.isSome_iff_exists.mp hres1.2
      have hu132 : u1 < 2 ^ 32 :=
        (handle_bounds hrep1.1.wf (ConLecheX86.Link.node?_of_viewL hnv1)).2
      obtain ⟨l1, hl1⟩ := Option.isSome_iff_exists.mp
        (ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hnv1)
      have hg1 := hgI.trans (c2_subst_step _ hsubsO hsub1)
      have hgoal1 : Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l1), σ1) :=
        hg1.trans ((c2_last _ hl1).trans (pure_run _))
      xrun hk stops ["prop_pw__c2_cls"]
      all_goals (try xacc)
      refine c2_tail W hk hz false x1 σ1 φ1 u1 l1
          ?hsp2 ?hdf2 ?hkept2 ?h132 ?h142 ?h152 ?hS2 ?hB2 ?hbx2 hu132 ?hbpT2 ?hbpF2 ?hal2 ?hlo82
        ?h242 ?harea2 ?hsr2 hlim hl1 hrep1 (hacc.of_geom hgeo1) hgeo1 hext1 (Nat.le_trans hφ1 hφc) hext1_pk
        ?hgT2 ?hgF2 ?hP2 (by simp only [ph]; omega) hal hneed harea hφt hrep
          (by first | exact hkey0 | simpa using hkey0)
      case hsp2 => rw [← hsp]; bv_omega
      case hdf2 => first | rfl | exact hdf
      case hkept2 => exact hkept
      case h132 => exact hsaved.2.2.2.1
      case h142 => exact hsaved.2.2.2.2.1
      case h152 => exact hsaved.2.2.2.2.2
      case hS2 => exact h14
      case hB2 => exact h15
      case hbx2 => exact zext32 hres1.1 hu132
      case hal2 => exact hal0
      case hlo82 => exact hlo8
      case h242 =>
        rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega, hsp]
        omega
      case harea2 => exact harea24
      case hsr2 => exact hsr'
      case hP2 =>
        rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
        show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
        simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        xent
      case hgT2 => intro h; exact absurd h (by decide)
      case hgF2 => intro _; exact hgoal1
      case hbpT2 => intro h; exact absurd h (by decide)
      case hbpF2 => intro _; exact h8shr
  ·
    have h9z : BitVec.setWidth 32 s.regs.r9.toBitVec = 0#32 := by assumption
    have h8z : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 := by assumption
    have hinn : inn = none := by
      cases inn with
      | none => rfl
      | some p =>
        obtain ⟨lps, us⟩ := p
        obtain ⟨h, hh, hc⟩ := hin
        exact absurd h9z (constOK_low_ne hh hc)
    have hmdo : ∀ lps us, md ≠ .outer lps us := by
      intro lps us hmd
      rw [hmd] at hout
      obtain ⟨h, hh, hc, -⟩ := hout
      exact absurd h8z (constOK_low_ne hh hc)
    have hmd2 : md = .plain ∨ md = .proj := by
      cases md with
      | plain => exact Or.inl rfl
      | proj => exact Or.inr rfl
      | outer lps us => exact absurd rfl (hmdo lps us)
    have hsubs0 : subs = [] := by
      rw [hsubs, hinn]
      rcases hmd2 with rfl | rfl <;> (first | rfl | simp [subsOf])
    have hpwd : pwOfDatumHF2 (PWDatum.lvl u []) x.σ = .ok (Level.zeronessOf l, x.σ) := by
      rw [pwOfDatum_lvl, bind_run (decLH_run hl), hc2]
      show (substAllLHF2 [] u >>= fun u' => decLH u' >>= fun l' => pure (Level.zeronessOf l')) x.σ = _
      rw [substAll_nil, bind_run (pure_run (σ := x.σ) u), bind_run (decLH_run hl)]
      exact pure_run _
    have hzc : ConLecheX86.Prove.Lvl.Zeroness.zclass l = 2 := by
      rcases zclass_cases l with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, -⟩
      · rw [he] at hc2; exact absurd hc2 (by decide)
      · rw [he] at hc2; exact absurd hc2 (by decide)
      · exact h
    have hnev := isNever_of_class2 hc2
    have hprop := isProp_of_class2 hc2
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat % 2 ^ 32 = u := by
      rw [zext32 hdi hu32]
      simp only [handle_eq] at hu32 ⊢
      omega
    refine wpS_callZeroness _ (F := ?Fz) (by xtgt) hz x x.x x.σ φc emp u l
      ?hmemz ?h14z ?h15z hrdi hl hrep.1 hlim hacc ?hareaz ?hlo8z ?halz ?hdfz ?hretz ?hendz
    case hmemz =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [hr24, ← h14, ← h15, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
      xent
    case h14z => rw [hsaved.2.2.2.2.1]; exact h14
    case h15z => rw [hsaved.2.2.2.2.2]; exact h15
    case hareaz => exact harea24
    case hlo8z => exact hlo8
    case halz => exact hal0
    case hdfz => first | rfl | exact hdf
    case hendz =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (pw_end W hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hretz =>
      intro s' hrax
      rw [hzc] at hrax
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rcases hmd2 with rfl | rfl
      ·
        have h80 : s.regs.r8.toBitVec = 0#64 := hout
        have hgoal : Goal (KView.withEnv W) x = .ok (some (Level.zeronessOf l), x.σ) := by
          rw [hinv, hsubs0, bind_run hpwd]
          exact pure_run _
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 2 := hrax
        xrun hk
        ·
          exfalso
          have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hrax'] at ha
          exact absurd ha (by decide)
        ·
          exfalso
          have ha : (s.regs.r8.toBitVec >>> 32 == 0#64) = false := by assumption
          rw [h80] at ha
          simp at ha
        ·
          xcut (.out (some (Level.zeronessOf l)) x.σ φc)
          · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [← hsp]; done) | (rw [← hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
              by first | exact hkept | assumption, by first | exact hsaved | assumption, h14, h15, hal, hneed, harea,
              hlim, hφt, hrep, Store.Ext.refl _, hφc, hgoal, by show (1#64 : BitVec 64).toNat = pwCode (some (Level.zeronessOf l)); simp only [pwCode, hprop]; first | rfl | decide, by first | exact hkey0 | simpa using hkey0⟩
          · refine ⟨x.x, ⟨hrep, hacc, KGeom.refl _, fun _ _ _ => rfl⟩,
              c2_out_mem W (b := t.regs.rsp.toBitVec - 24#64) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
              (v3 := s.regs.r12.toBitVec) (by bv_omega) ?_ (by assumption) ?_⟩
            · rw [show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec from by bv_omega]
              exact h24
            rw [← hsp, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
            simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            xent
          · first | omega | (simp only [ph]; omega) | (simp; omega)
        ·
          exfalso
          have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 1#32 := by assumption
          rw [hrax'] at ha
          exact absurd ha (by decide)
      ·
        have h8p : s.regs.r8.toBitVec = BitVec.ofNat 64 4294967296 := hout
        have hgoal : Goal (KView.withEnv W) x = .ok (none, x.σ) := by
          rw [hinv, hsubs0, bind_run hpwd, hnev]
          exact pure_run _
        have hrax' : s'.regs.rax.toBitVec = BitVec.ofNat 64 2 := hrax
        have h8s : s.regs.r8.toBitVec >>> 32 ≠ 0#64 := by rw [h8p]; decide
        xrun hk
        ·
          exfalso
          have ha : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hrax'] at ha
          exact absurd ha (by decide)
        ·
          xcut (.out none x.σ φc)
          · exact ⟨UInt64.toBitVec_inj.mp (by first | (rw [← hsp]; done) | (rw [← hsp]; bv_omega) | bv_omega), by first | rfl | exact hdf,
              by first | exact hkept | assumption, by first | exact hsaved | assumption, h14, h15, hal, hneed, harea,
              hlim, hφt, hrep, Store.Ext.refl _, hφc, hgoal, by simp only [pwCode]; first | rfl | decide, by first | exact hkey0 | simpa using hkey0⟩
          · refine ⟨x.x, ⟨hrep, hacc, KGeom.refl _, fun _ _ _ => rfl⟩,
              c2_out_mem W (b := t.regs.rsp.toBitVec - 24#64) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
              (v3 := s.regs.r12.toBitVec) (by bv_omega) ?_ (by assumption) ?_⟩
            · rw [show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec from by bv_omega]
              exact h24
            rw [← hsp, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by bv_omega,
              show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by bv_omega]
            simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            xent
          · first | omega | (simp only [ph]; omega) | (simp; omega)

end Regions

end ConLecheX86.F2.Prove.F7.Pw164
