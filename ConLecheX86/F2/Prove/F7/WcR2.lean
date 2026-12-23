import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

theorem Com.next {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle} {s : MachineData}
    (hC : Com W K n f y t σ x φ P sp rest s) {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {P' : List Handle} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = P'.length) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120) (hsppk : sp'.toNat ≤ (pk t P').toNat)
    (hP : 16 * P'.length + 120 ≤ t.regs.rsp.toBitVec.toNat) (hφ : φ' ≤ φ) (hmod : rest σ = rest' σ')
    (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) x x') (hext : σ.store.Ext σ'.store)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img)
    (hlive : ∀ p ∈ P', LiveE σ'.store p) (hcheap : y.a.f = true → P' = []) :
    Com W K n f y t σ' x' φ' P' sp' rest' s' := by
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, -, hbp0, -, h140, h150, -, -, -, -, -, -, hn, hyn, hφy, hpk0,
    hmod0, -, hgeo0, hext0, hacc0, -, -⟩ := hC
  exact ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, by rw [hbp]; exact hbp0, h12, by rw [h14, h140],
    by rw [h15, h150], hdf, hkept, hal, hlim, hsppk, hP, hn, hyn, by omega,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hpk0 hext_pk, hmod0.trans hmod, hrep, hgeo0.trans hgeo,
    hext0.trans hext, hacc0.of_geom hgeo, hlive, hcheap⟩

omit [XHost] in
/-- A node of four words (`letE`, `proj`, `const`): its eight units inside the arena. -/
theorem node4_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (h4 : (Node.e e).words = 4) : h + 8 ≤ img.us.length := by
  have hs := (live_facts2 hok hv).2.2.2.1
  have hsm : (Node.e e).small = false := by
    cases e <;> first | rfl | (simp [Node.words] at h4)
  rw [units_big hsm, h4] at hs
  exact hs

omit [XHost] in
/-- The fields of a live expression node (`ArenaOK2`'s `FieldsOK2`, in units). -/
theorem fields_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : FieldsOK2 img.us h (.e e) :=
  (live_facts2 hok hv).2.1

section ModelLet
variable {L}
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {mf : Nat} {P : List Handle} {cur : Handle}
  {σ : RState}

omit [XHost] in
theorem let_cheap {ty v b : Handle} (hv : σ.store.viewE? cur = some (.letE ty v b)) (hc : c = true) {e1 : Handle}
    {σ1 : RState} (hi : Red.inst1F2 b v 0 σ = .ok (e1, σ1)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = whnfCoreLoopWF2 L.lim L.C fe e k d c mf (pushKey (!c) cur P) e1 σ1 := by
  subst hc
  rw [loop_let hv]
  simp [hi, contK, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
theorem let_miss {ty v b : Handle} (hv : σ.store.viewE? cur = some (.letE ty v b)) (hc : c = false) {σ0 : RState}
    (hp : probeU fe e .whnfCore cur σ = .ok (none, σ0)) {e1 : Handle} {σ1 : RState}
    (hi : Red.inst1F2 b v 0 σ0 = .ok (e1, σ1)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = whnfCoreLoopWF2 L.lim L.C fe e k d c mf (pushKey (!c) cur P) e1 σ1 := by
  subst hc
  rw [loop_let hv]
  simp [hp, hi, contK, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

omit [XHost] in
theorem let_hit {ty v b : Handle} (hv : σ.store.viewE? cur = some (.letE ty v b)) (hc : c = false) {σ0 : RState}
    {r : Handle} (hp : probeU fe e .whnfCore cur σ = .ok (some r, σ0)) :
    whnfCoreLoopWF2 L.lim L.C fe e k d c (mf + 1) P cur σ = finH L fe e c P r σ0 := by
  subst hc
  rw [loop_let hv]
  simp [hp, bind, StateT.bind, Pure.pure, StateT.pure, Except.pure, Except.bind]

end ModelLet

/-- The memory entries of the cut table behind a constant (so that `xenter`'s `region_enter_at` finds the memory
assertion as an application: the table's memory entries are existentials over the locals). -/
def memS (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cut (KView.withEnv W) → MachineData → DataMem → Prop :=
  (cuts W K L n y R ra t).mem

/-- The cut table with its memory entries behind `memS`: the same table (`cutsS_eq`, by `rfl`). -/
def cutsS (n : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (KView.withEnv W)) where
  lab := (cuts W K L n y R ra t).lab
  pre := (cuts W K L n y R ra t).pre
  mem := memS W K L n y R ra t
  meas := (cuts W K L n y R ra t).meas

omit [XHost] in
theorem room16L {r v lim : BitVec 64} (h16 : 16 ≤ r.toNat) (hv : v.toNat = r.toNat - 16) (h : v.ult lim = false) :
    lim.toNat + 16 ≤ r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  omega

theorem r_contk {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur r : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.contk σ x φ mf P cur r) := by
  show (cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC, hbx, hax, hcur, hr, hφm⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hspn : s.regs.rsp.toBitVec.toNat = (pk t P).toNat := by rw [hsp]
  have hlo16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h8 : fb t + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]
  have hpkn := pk_toNat_r2 hP120
  have hfbn := fb_toNat (t := t) (by omega)
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hFr : WrOK s.regs.rbp.toBitVec 128 := hbp ▸ wr_in harea (by omega) (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hTop : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := wr_in harea (by rw [hr16]; omega) (by rw [hr16]; omega)
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  rw [← hsp, area_push hlo16]
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  have hr32 : r < 2 ^ 32 := (Whnf.live_facts hrep.1 hr).2.2.2.2
  xrun hk
  ·
    xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (Whnf.end_any hm (by xent))
  ·
    rename_i hc
    have hf := cheap_true hc
    have hP0 := hcheap hf
    subst hP0
    xcut (.loop σ x φ mf [] r)
    · refine ⟨f, Com.next W K ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
        hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ hsp rfl h12 rfl rfl hdf hkept
        hal hlim hsppk hP120 (Nat.le_refl _) (by rw [hf]; rfl) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        (fun _ h => absurd h (List.not_mem_nil)) (fun _ => rfl), Whnf.zext32 hax hr32, hr, hφm⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56] at hm
      rw [← hsp, area_push hlo16]
      simp only [Fr, KnotWords, LimitCell]
      xsep hm
    · show φ * 2 ^ 66 + 0 < φ * 2 ^ 66 + (2 ^ 64 + 3)
      omega
  ·
    rename_i hc hl
    have hf := cheap_false hc
    have hroom := room16L (r := s.regs.rsp.toBitVec) (by omega)
      (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) hl
    have hP' : 16 * (cur :: P).length + 120 ≤ t.regs.rsp.toBitVec.toNat := by
      simp only [List.length_cons]; omega
    have hpk' := pk_toNat_r2 hP'
    xcut (.loop σ x φ mf (cur :: P) r)
    · refine ⟨f, Com.next W K ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
        hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ (by rw [pk_cons, hsp]) rfl
        ?_ rfl rfl hdf hkept (by omega) (by simp only [List.length_cons] at hpk' ⊢; omega) (Nat.le_refl _) hP'
        (Nat.le_refl _) (by rw [hf]; rfl) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) ?_ (fun h => by rw [hf] at h; cases h),
        Whnf.zext32 hax hr32, hr, hφm⟩
      · show (s.regs.r12.toBitVec + 1#64).toNat = (cur :: P).length
        have := s.regs.r12.toBitVec.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h12, List.length_cons]
        omega
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hcur
        · exact hlive p hp
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56, w32_of hbx, ← hsp] at hm
      simp only [Fr, KnotWords, LimitCell]
      rw [← pend_push t cur P, pk_cons, ← hsp,
        show s.regs.rsp.toBitVec - 16#64 + 4#64 = s.regs.rsp.toBitVec - 12#64 by bv_omega]
      xsep hm
    · show φ * 2 ^ 66 + 0 < φ * 2 ^ 66 + (2 ^ 64 + 3)
      omega

/-- `done_key`: full mode and `r ≠ cur` push `cur`; the finish. -/
theorem r_donek {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (P : List Handle) (cur r : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.donek σ x φ P cur r) := by
  show (cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC0, hbx, hax, hcur, hr⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC0
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hspn : s.regs.rsp.toBitVec.toNat = (pk t P).toNat := by rw [hsp]
  have hlo16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h8 : fb t + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]
  have hpkn := pk_toNat_r2 hP120
  have hfbn := fb_toNat (t := t) (by omega)
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hFr : WrOK s.regs.rbp.toBitVec 128 := hbp ▸ wr_in harea (by omega) (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hTop : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := wr_in harea (by rw [hr16]; omega) (by rw [hr16]; omega)
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  have hr32 : r < 2 ^ 32 := (Whnf.live_facts hrep.1 hr).2.2.2.2
  have hC : Com W K n f y t σ x φ P (pk t P)
      (finH L y.fe y.e y.a.f (pushKey (!y.a.f && !(r == cur)) cur P) r) s :=
    ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
      hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩
  xrun hk
  ·
    rename_i hc
    have hf := cheap_true hc
    xcut (.finish σ x φ P r)
    · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _)
        (by rw [hf]; rfl) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, Whnf.zext32 hax hr32, hr⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56] at hm
      simp only [Fr, KnotWords, LimitCell]
      xsep hm
    · show φ * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 64 + 2)
      omega
  ·
    rename_i _ he
    have hrc := eq32_of hax hbx hr32 hcur32 he
    subst hrc
    xcut (.finish σ x φ P r)
    · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _)
        (by simp [pushKey]) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, Whnf.zext32 hax hr32, hr⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56] at hm
      simp only [Fr, KnotWords, LimitCell]
      xsep hm
    · show φ * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 64 + 2)
      omega
  ·
    rename_i hc he
    have hf := cheap_false hc
    have hrc := ne32_of hax hbx he
    xcut (.donep σ x φ P cur r)
    · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl hdf hkept hal hlim hsppk hP120 (Nat.le_refl _)
        (by simp [pushKey, hf, hrc]) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) hlive hcheap, hbx,
        Whnf.zext32 hax hr32, hcur, hr, hf⟩
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56] at hm
      simp only [Fr, KnotWords, LimitCell]
      xsep hm
    · show φ * 2 ^ 66 + (2 ^ 64 + 1) < φ * 2 ^ 66 + (2 ^ 64 + 2)
      omega

theorem r_donep {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (P : List Handle) (cur r : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.donep σ x φ P cur r) := by
  show (cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC, hbx, h13, hcur, hr, hf⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hspn : s.regs.rsp.toBitVec.toNat = (pk t P).toNat := by rw [hsp]
  have hlo16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h8 : fb t + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]
  have hpkn := pk_toNat_r2 hP120
  have hfbn := fb_toNat (t := t) (by omega)
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hFr : WrOK s.regs.rbp.toBitVec 128 := hbp ▸ wr_in harea (by omega) (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hTop : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := wr_in harea (by rw [hr16]; omega) (by rw [hr16]; omega)
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  rw [← hsp, area_push hlo16]
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  xrun hk
  · xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (Whnf.end_any hm (by xent))
  · rename_i hl
    have hroom := room16L (r := s.regs.rsp.toBitVec) (by omega)
      (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) hl
    have hP' : 16 * (cur :: P).length + 120 ≤ t.regs.rsp.toBitVec.toNat := by
      simp only [List.length_cons]; omega
    have hpk' := pk_toNat_r2 hP'
    xcut (.finish σ x φ (cur :: P) r)
    · refine ⟨f, Com.next W K ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
        hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ (by rw [pk_cons, hsp]) rfl
        ?_ rfl rfl hdf hkept (by omega) (by simp only [List.length_cons] at hpk' ⊢; omega) (Nat.le_refl _) hP'
        (Nat.le_refl _) rfl hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl) ?_ (fun h => by rw [hf] at h; cases h), h13, hr⟩
      · show (s.regs.r12.toBitVec + 1#64).toNat = (cur :: P).length
        have := s.regs.r12.toBitVec.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h12, List.length_cons]
        omega
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hcur
        · exact hlive p hp
    · show ∃ _ : Loc, _
      refine ⟨l, ?_⟩
      rw [← h8, ← h56, w32_of hbx, ← hsp] at hm
      simp only [Fr, KnotWords, LimitCell]
      rw [← pend_push t cur P, pk_cons, ← hsp,
        show s.regs.rsp.toBitVec - 16#64 + 4#64 = s.regs.rsp.toBitVec - 12#64 by bv_omega]
      xsep hm
    · show φ * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 64 + 1)
      omega

set_option maxHeartbeats 1600000 in
/-- The let arm: the lookup, `inst1_m`. -/
theorem r_lett {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.lett σ x φ mf P cur) := by
  show (cutsS W K L n y R ra t).Region _ _
  xenter hk
  obtain ⟨f, hC0, hbx, hφm, ty, v, b, hv⟩ := hpre
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hsppk,
    hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩ := hC0
  refine wpS_exists (fun l => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hspn : s.regs.rsp.toBitVec.toNat = (pk t P).toNat := by rw [hsp]
  have hlo16 : y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have h56 : y.S + 56#64 = s.regs.r14.toBitVec + 56#64 := by rw [hS]
  have h8 : fb t + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hbp]
  have hpkn := pk_toNat_r2 hP120
  have hfbn := fb_toNat (t := t) (by omega)
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hFr : WrOK s.regs.rbp.toBitVec 128 := hbp ▸ wr_in harea (by omega) (by omega)
  have hr16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hTop : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := wr_in harea (by rw [hr16]; omega) (by rw [hr16]; omega)
  show wpS _ _ _ _ (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
    KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))
  have hcur : LiveE σ.store cur := by simp [LiveE, hv]
  have hC : Com W K n f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s :=
    ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal,
      hlim, hsppk, hP120, hn, hyn, hφy, hpk0, hmod, hrep, hgeo, hext, hacc, hlive, hcheap⟩
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hcur32 : cur < 2 ^ 32 := (Whnf.live_facts hrep.1 hcur).2.2.2.2
  simp only [Fr, KnotWords, LimitCell]
  rw [h56, h8]
  have hok := hrep.1
  obtain ⟨htyh, hvh, hbh, hvl, hbl⟩ := let_kids hok.wf hv
  have hF : u64At x.img.us (cur + 2) = pack ty v ∧ u64At x.img.us (cur + 6) = pack b 0 :=
    fields_of hok hv
  have h4 := node4_span hok hv rfl
  have hv32 : v < 2 ^ 32 := (Whnf.live_facts hok hvl).2.2.2.2
  have hb32 : b < 2 ^ 32 := (Whnf.live_facts hok hbl).2.2.2.2
  have hty32 : ty < 2 ^ 32 := Nat.lt_trans htyh hcur32
  have hu3 : x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 v := (u64At_pack hF.1 hty32 hv32).2
  have hu6 : x.img.us.getD (cur + 6) 0 = BitVec.ofNat 32 b := (u64At_pack hF.2 hb32 (by decide)).1
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_at harea (by rw [hr8]; omega) (by rw [hr8]; omega)
  xrun hk
  ·
    rename_i hc
    have hf := cheap_false hc
    wcallK2 H.get with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, cur⟩ : KArgs (KView.withEnv W) Handle)
      (frame := F0)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell]
      rw [h56, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨Whnf.zext32 hbx hcur32, hcur⟩
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hslack
    case hneed =>
      show y.lo.toNat + N.ng + 8 ≤ s.regs.rsp.toBitVec.toNat
      have := H.hng; unfold cStackSlack at hslack this; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hφ1' : φ1 ≤ φ := hφ1
      simp only [KAt]
      have hacc1 : KAcc (KView.withEnv W) y.S y.B x1 := hacc.of_geom hgeo1
      xrun hk
      ·
        rename_i hz
        cases v1 with
        | none => exact absurd (Whnf.low32_ne0 hres1 hz) id
        | some r1 =>
        obtain ⟨hr1, hl1⟩ := hres1
        have hr132 : r1 < 2 ^ 32 := (Whnf.live_facts hrep1.1 hl1).2.2.2.2
        xcut (.finish σ1 x1 φ1 P r1)
        · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120 hφ1'
            (let_hit hv hf hm1) hrep1 hgeo1 hext1 hext1_pk (fun p hp => (hlive p hp).ext hext1) hcheap,
            Whnf.zext32 hr1 hr132, hl1⟩
        · show ∃ _ : Loc, _
          refine ⟨l, ?_⟩
          rw [← h8, hsp] at hm
          simp only [Fr]
          xsep hm
        · show φ1 * 2 ^ 66 + 2 ^ 64 < φ * 2 ^ 66 + (2 ^ 65 + 3)
          omega
      ·
        rename_i hz
        cases v1 with
        | some r1 =>
          obtain ⟨hr1, hl1⟩ := hres1
          obtain ⟨hr0, -, -, -, hr132⟩ := Whnf.live_facts hrep1.1 hl1
          exact absurd (Whnf.low32_eq0 hr1 hr132 hz) hr0
        | none =>
        have hok1 := hrep1.1
        have hv1 : σ1.store.viewE? cur = some (.letE ty v b) := hext1.viewE? hv
        have hF1 : u64At x1.img.us (cur + 2) = pack ty v ∧ u64At x1.img.us (cur + 6) = pack b 0 :=
          fields_of hok1 hv1
        have h41 := node4_span hok1 hv1 rfl
        have hu31 : x1.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 v := (u64At_pack hF1.1 hty32 hv32).2
        have hu61 : x1.img.us.getD (cur + 6) 0 = BitVec.ofNat 32 b := (u64At_pack hF1.2 hb32 (by decide)).1
        have hBacc1 : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
        rw [Whnf.KCells_eq, hB]
        xrun hk
        wcallK2 H.i1 with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨b, v, 0⟩⟩ : KArgs (KView.withEnv W) HHN)
          (frame := F2)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
          rw [hB, hsp]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          refine ⟨?_, ?_, rfl, hbl.ext hext1, hvl.ext hext1⟩
          · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b
            rw [hbx]; exact unit_val hu61 hb32
          · show (BitVec.setWidth 64 (x1.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v
            rw [hbx]; exact unit_val hu31 hv32
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; omega
        case htop => show φ1 ≤ fuelTop; omega
        case hlo => exact hslack
        case hneed =>
          show y.lo.toNat + N.n1 + 8 ≤ s.regs.rsp.toBitVec.toNat
          have := H.hn1; unfold cStackSlack at hslack this; omega
        case hacc => exact hacc1
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
        case hret =>
          intro s2 e2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          obtain ⟨hr2, hl2⟩ := hres2
          have hφ2' : φ2 ≤ φ1 := hφ2
          simp only [KAt]
          xrun hk
          xcut (.contk σ2 x2 φ2 mf P cur e2)
          · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120
              (by omega) (let_miss hv hf hm1 hm2) hrep2 (hgeo1.trans hgeo2) (hext1.trans hext2)
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
              (fun p hp => ((hlive p hp).ext hext1).ext hext2) hcheap, hbx, hr2,
              (hcur.ext hext1).ext hext2, hl2, by omega⟩
          · show ∃ _ : Loc, _
            refine ⟨l, ?_⟩
            rw [← h8, hsp] at hm
            simp only [Fr]
            xsep hm
          · show φ2 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 65 + 3)
            omega
  ·
    rename_i hc
    have hf := cheap_true hc
    rw [Whnf.KCells_eq, hB]
    xrun hk
    wcallK2 H.i1 with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨b, v, 0⟩⟩ : KArgs (KView.withEnv W) HHN)
      (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, Whnf.KCells_eq]
      rw [hB, h56, hsp]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨?_, ?_, rfl, hbl, hvl⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b
        rw [hbx]; exact unit_val hu6 hb32
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v
        rw [hbx]; exact unit_val hu3 hv32
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hslack
    case hneed =>
      show y.lo.toNat + N.n1 + 8 ≤ s.regs.rsp.toBitVec.toNat
      have := H.hn1; unfold cStackSlack at hslack this; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (Whnf.end_any hm' (by xent))))
    case hret =>
      intro s1 e1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      have hφ1' : φ1 ≤ φ := hφ1
      simp only [KAt]
      xrun hk
      xcut (.contk σ1 x1 φ1 mf P cur e1)
      · exact ⟨f, Com.next W K hC hsp rfl h12 rfl rfl (by first | rfl | exact hdf) hkept hal hlim hsppk hP120 hφ1'
          (let_cheap hv hf hm1) hrep1 hgeo1 hext1 hext1_pk (fun p hp => (hlive p hp).ext hext1) hcheap, hbx, hr1,
          hcur.ext hext1, hl1, Nat.le_trans hφ1' hφm⟩
      · show ∃ _ : Loc, _
        refine ⟨l, ?_⟩
        rw [← h8, hsp] at hm
        simp only [Fr]
        xsep hm
      · show φ1 * 2 ^ 66 + (2 ^ 64 + 3) < φ * 2 ^ 66 + (2 ^ 65 + 3)
        omega

end ConLecheX86.F2.Prove.F7.WhnfCore
