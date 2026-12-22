import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.Hand.Prove.F7.WcFill

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy

/-- The code of `whnf_core_ua__wm`'s block after its loop. -/
def ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm : Program := ⸨prog|
  movl 32(%rbp), %eax
  xorl %ebx, %ebx⸩

theorem ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq :
    ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm =
      ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core_ua__wm" ++
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm := rfl

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

omit [XHost] in
/-- Written cells in front of a buffer's rest are the buffer of both lists. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.buf_join (a : BitVec 64) (as ws : List (BitVec 32))
    (sz : Nat) :
    (ConLecheX86.Prove.Store.pointsToWords32 a as ∗
      Buf (a + BitVec.ofNat 64 (4 * as.length)) ws (sz - 4 * as.length)) = Buf a (as ++ ws) sz := by
  have e1 : a + BitVec.ofNat 64 (4 * as.length) + BitVec.ofNat 64 (4 * ws.length) =
      a + BitVec.ofNat 64 (4 * (as ++ ws).length) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, List.length_append, Nat.mul_add]
  have e2 : sz - 4 * as.length - 4 * ws.length = sz - 4 * (as ++ ws).length := by
    rw [List.length_append]; omega
  simp only [Buf, ConLecheX86.Prove.Store.pointsToWords32_append, e1, e2, sepConj_assoc]

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_acc (st : Store) : ∀ (h : Handle) (acc : List Handle),
    Red.appArgsAccS st h acc = (Red.appArgsAccS st h []).map (· ++ acc) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    rw [Red.appArgsAccS.eq_def st h acc, Red.appArgsAccS.eq_def st h []]
    rcases hv : st.viewE? h with _ | v
    · simp
    · cases v with
      | app f y =>
        simp only
        by_cases hf : f < h
        · simp only [hf, ite_true]
          rw [ih f hf (y :: acc), ih f hf [y]]
          cases Red.appArgsAccS st f [] <;> simp
        · simp [hf]
      | _ => simp

omit [XHost] in
/-- Opening a pure fact of the memory assertion (WhnfCoreUaExit's `wpS_pureL`). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.wpS_pureL [XHost] {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
/-- A bind whose first step answers. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.rm_bind_of_ok {α β : Type} {x : RM α} {f : α → RM β}
    {s s1 : RState} {a : α} (h : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  simp only [bind, StateT.bind, h, Except.bind]

omit [XHost] in
/-- **One application of `mkAppN`**: the store's `mkApp2` of the head and the first argument, then the rest. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_step (cs : List Handle) {f c h : Handle}
    {σ : RState} {st1 : Store} (hmk : σ.store.mkApp2 f c = some (h, st1)) :
    Red.mkAppNF2 f (c :: cs) σ = Red.mkAppNF2 h cs { σ with store := st1 } := by
  conv => lhs; rw [Red.mkAppNF2]
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.rm_bind_of_ok ?_
  show Red.runW (fun st => st.internEC2 (.app f c)) σ = _
  exact ConLecheX86.Link.Red.runW_ok.2 ⟨st1, hmk, rfl⟩

omit [XHost] in
/-- The spine walks keep their answers when the store grows (DsAppApp's `appArgsAccS_ext`, the same proof). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) (acc : List Handle) {as : List Handle},
      Red.appArgsAccS st h acc = some as → Red.appArgsAccS st' h acc = some as := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc as hf
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hfh] at hf
          rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app (hx.viewE? hv) hfh]
          exact ih f hfh (a :: acc) hf
        · rw [Red.appArgsAccS, hv] at hf; simp only [hfh, ite_false] at hf; cases hf
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna] at hf
        rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.numArgsS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) (n : Nat) {kk : Nat},
      Red.numArgsS st h n = some kk → Red.numArgsS st' h n = some kk := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n kk hf
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hfh] at hf
          rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app (hx.viewE? hv) hfh]
          exact ih f hfh (n + 1) hf
        · rw [Red.numArgsS, hv] at hf; simp only [hfh, ite_false] at hf; cases hf
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna] at hf
        rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appFnS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) {f : Handle}, Red.appFnS st h = some f → Red.appFnS st' h = some f := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro f hf
    cases hv : st.viewE? h with
    | none => rw [Red.appFnS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ g a, v = .app g a
      · obtain ⟨g, a, rfl⟩ := hav
        by_cases hgh : g < h
        · rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hgh] at hf
          rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app (hx.viewE? hv) hgh]
          exact ih g hgh hf
        · rw [Red.appFnS, hv] at hf; simp only [hgh, ite_false] at hf; cases hf
      · have hna : ∀ g a, v ≠ .app g a := fun g a he => hav ⟨g, a, he⟩
        rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna] at hf
        rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
/-- **One more argument on a spine**: `g = app a c` in the grown store, `a` older than `g`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.spine_step {st st' : Store} (hx : st.Ext st') {g a c : Handle}
    (hv : st'.viewE? g = some (.app a c)) (hag : a < g) {k hd : Nat} {pre : List Handle}
    (h1 : Red.numArgsS st a 0 = some k) (h2 : Red.appFnS st a = some hd) (h3 : Red.appArgsAccS st a [] = some pre) :
    Red.numArgsS st' g 0 = some (k + 1) ∧ Red.appFnS st' g = some hd ∧
      Red.appArgsAccS st' g [] = some (pre ++ [c]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hag, ConLecheX86.F2.Prove.F5.Spine.numArgsS_shift,
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.numArgsS_ext hx a 0 h1]
    rfl
  · rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hag]
    exact ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appFnS_ext hx a h2
  · rw [ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hag, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_acc,
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_ext hx a [] h3]
    rfl

omit [XHost] in
/-- **One `st_mk_app` at the knot form's level**: the image after the call stands for the grown state, with the
geometry, the store's growth, the pads kept, and the new node an application of the two. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mk_step {V : KView} (hV : TablesKeep2 V.T) {fe : EnvV}
    {x : KImg V} {σ : RState} (hrep : KRep V fe x σ) {f c h : Handle} {st' : Store} {img' : StoreImg2}
    (hlf : LiveE σ.store f) (hlc : LiveE σ.store c) (hmk : σ.store.mkApp2 f c = some (h, st'))
    (hok' : StoreImgOK2 st' img') (hgr : Grow2 x.img img') :
    KRep V fe { x with img := img' } { σ with store := st' } ∧ KGeom V x { x with img := img' } ∧
      σ.store.Ext st' ∧ KPadsKept σ.store st' x.img img' ∧ st'.viewE? h = some (.app f c) ∧ f < h ∧ c < h ∧
      LiveE st' h := by
  have hwf := hrep.1.wf
  have hdf := decode_of_live hwf hlf
  have hdc := decode_of_live hwf hlc
  obtain ⟨hwf', hX, hN, -⟩ := ConLecheX86.Link.intern2_spec (v := .e (.app f c)) hwf
    (by simp only [Store.KidsOK, hdf, hdc, and_self]) hmk
  have hvok' := hV.app hmk hrep.1 hok' hgr hrep.2.1
  have hstep := ConLecheX86.F2.Prove.F5.MkAppN.step_mkApp (ConLecheX86.F2.Prove.F5.MkAppN.step_refl _ _) hrep.1 hmk
    hgr (Store.Ext.refl _) ⟨hdf, hdc⟩
  have hview : st'.viewE? h = some (.app f c) := ConLecheX86.Link.viewE_of_node hN
  obtain ⟨hfh, hch, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf' hview
  refine ⟨⟨hok', hvok', V.env_step hrep.2.2.1 hrep.1 hX hstep, V.h_step hrep.2.2.2.1 hX,
      V.kept_step hrep.2.2.2.2 hrep.1 hX hstep⟩,
    ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩, hX,
    ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old, hview, hfh, hch, ?_⟩
  simp only [LiveE, hview, Option.isSome_some]

set_option maxHeartbeats 16000000 in
/-- **The region of `.wm`** (`i` cells left to fill from `cur`, `ws` written): the fill loop on `rcx` to its end,
then the block's two instructions into `.mk` with no argument applied yet. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.r_wm {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg (KView.withEnv W)) (φ v k : Nat) (ws : List (BitVec 32)) (i cur : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.wm σ x φ v k ws i cur) := by
  intro s hpre m hmem
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hHK, hacc, hbl, hbx, hcx, hdx, hsi, h13, h12, hnum, hi1,
    hik, happ, hlv, hlc⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, ⟨-, -, hliv⟩, -, -, -, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hwf := hStp.1.1.wf
  have hk7 := hk
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre] at hk7
  have hbw := X86WP.infix_append_right (X86WP.infix_append_left hk7)
  rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq] at hbw
  have hbm := X86WP.infix_append_right hk7
  rw [List.length_append, ← Nat.add_assoc] at hbm
  obtain ⟨kw, hbw, hbm⟩ : ∃ kw, XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core_ua__wm" ++
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.restWm) kw ∧
      XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_mk (kw + ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm.length) :=
    ⟨_, hbw, hbm⟩
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge k
  have hpk := (pk t []).isLt
  have hbz : bufSz k < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz k))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k).toNat = (pk t []).toNat - bufSz k := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hlobb : y.lo.toNat ≤ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k).toNat := by omega
  obtain ⟨l, hm⟩ := sat_sepExists.1 hmem
  obtain ⟨⟨h16, h24, h32⟩, hm⟩ := sat_pure_sepConj.1 hm
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hbw
    (e := kw + ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.u_wm.length) ?he y x σ φ emp
    (Fr ra t y.a.d false l [] ∗
      Buf (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k + BitVec.ofNat 64 (4 * i)) ws (bufSz k - 4 * i) ∗ R)
    cur (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t k) i ?hmem ?h15 hcx hsi hdx hi1 hnum ?hbuf ?hwr hStp.1 hacc
    ?hret m hm
  case he =>
    rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.u_wm_eq, List.length_append, Nat.add_assoc]
  case hmem =>
    simp only [KAt]
    rw [hsp]
    xent
  case h15 => rw [h15]; exact hB15
  case hbuf => omega
  case hwr =>
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)]
    omega
  case hret =>
    intro s' args hargs hlen
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    have hall : Red.appArgsAccS σ.store y.a.i [] = some (args ++ ws.map BitVec.toNat) := by
      rw [← happ, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.appArgsAccS_acc, hargs]; rfl
    have hliv' : ∀ c ∈ args ++ ws.map BitVec.toNat, LiveE σ.store c :=
      appArgs_live hwf y.a.i [] _ hall (by simp)
    have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (hliv' a (List.mem_append_left _ ha)).lt32 hwf
    have hmapA : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left (fun a ha => by
        simp only [Function.comp, BitVec.toNat_ofNat, id]; exact Nat.mod_eq_of_lt (hal32 a ha))
    have hws' : (args.map (BitVec.ofNat 32) ++ ws).length = k := by
      simp only [List.length_append, List.length_map]; omega
    obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
    have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
    rw [← hfr, ← hbp] at hsr hsw
    simp only [KAt, Fr, LocCells]
    rw [← hbp]
    xrun hk
    have hk64 : k < 2 ^ 64 := by rw [← h12]; exact BitVec.isLt _
    refine X86WP.Loop.nil_exit (l := "whnf_core_ua__mk") (X86WP.Loop.label_head hbm rfl) ?_
    xcut (.mk σ σ x φ v (args.map (BitVec.ofNat 32) ++ ws) 0 v)
    · refine ⟨hEnt, ⟨?_, hbp, h14, h15, hdf, Kept.intro⟩, hStp, hHK, hacc, by rw [hws']; exact hbl, by first | rfl | trivial,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlv, hlv, Store.Ext.refl _, hlv,
        fun k0 hd pre e1 e2 e3 => ⟨by simpa using e1, e2, by simpa using e3⟩⟩
      · rw [hws']; exact hsp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 l.w32)).toNat = v
        have h32v : v < 2 ^ 32 := hlv.lt32 hwf
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h32]
        omega
      · rw [hws']; exact h13
      · rw [hws']; exact h12
      · rw [hws']; omega
      · rw [hall, List.map_append, hmapA]
      · first | rfl | rw [List.drop_zero]
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
          exact hliv' a (List.mem_append_left _ ha)
        · exact hliv' _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
      rw [hws']
      refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
      rw [← ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.buf_join, List.length_map, hlen]
      simp only [Fr, LocCells]
      rw [← hbp]
      rw [hsp] at hm
      xsep hm
    all_goals first | omega | (simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts]; omega)

omit [XHost] in
/-- `S_FUEL`'s test before a step of 3 (`subq $3; jb`): no borrow means at least 3. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos3 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 3#64 = false)
    (h2 : φ < 2 ^ 64) : 3 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub3 {φ : Nat} (h1 : 3 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 3#64 = BitVec.ofNat 64 (φ - 3) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.drop_cons_getD {ws : List (BitVec 32)} {j : Nat}
    (hj : j < ws.length) : ws.drop j = ws.getD j 0#32 :: ws.drop (j + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.drop_eq_getElem_cons hj

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.take_succ_getD {ws : List (BitVec 32)} {j : Nat}
    (hj : j < ws.length) : ws.take (j + 1) = ws.take j ++ [ws.getD j 0#32] := by
  simp only [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.toList_some,
    Option.getD_some]

omit [XHost] in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.getD_mem {ws : List (BitVec 32)} {j : Nat}
    (hj : j < ws.length) : ws.getD j 0#32 ∈ ws := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

omit [XHost] in
/-- The empty application list answers the head. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_nil (f : Handle) (σ : RState) :
    Red.mkAppNF2 f [] σ = .ok (f, σ) := by
  rw [Red.mkAppNF2]; rfl

omit [XHost] in
/-- The head's own spine (not an application): no argument, itself, no argument list. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.spine_lam {st : Store} {v ty b : Handle}
    (hv : st.viewE? v = some (.lam ty b)) :
    Red.numArgsS st v 0 = some 0 ∧ Red.appFnS st v = some v ∧ Red.appArgsAccS st v [] = some [] := by
  have hna : ∀ f a, NodeE.lam ty b ≠ .app f a := fun f a h => by cases h
  exact ⟨ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna,
    ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hv hna []⟩

set_option maxHeartbeats 16000000 in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.r_mk {k0 : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.uaPre k0)
    {N : ConLecheX86.Prove.F7.WhnfCore.Needs} (H : Hyp W K L N) (hV : TablesKeep2 (KView.withEnv W).T)
    {nd : Nat} (hnd : nd ≤ 65536)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app"))
    (nua n : Nat) (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ σ1 : RState) (x : KImg (KView.withEnv W)) (φ v : Nat) (ws : List (BitVec 32)) (j a : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t)
      (.mk σ σ1 x φ v ws j a) := by
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hStp, hHK, hacc, hbl, hbx, hax, h13, h12, hj, happ, hinv, hcs,
    hla, hlv, hx1, hlv1, hspA⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨hS14, hB15, ⟨-, -, hliv⟩, -, hφn, hφtop, hslk, -⟩, ⟨-, -, harea⟩, hlimt⟩ := hE
  have hS0 := hStp
  obtain ⟨hrep, hgeo, hext, hpads, hφy⟩ := hS0
  have hwf := hrep.1.wf
  have hsl : cStackSlack = 1048576 := rfl
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hfb := R1Aux.fb_toNat ht120
  have hpkN : (pk t []).toNat = t.regs.rsp.toBitVec.toNat - 120 := by rw [pk_nil]; exact hfb
  have h4 := bufSz_ge ws.length
  have hm16 := bufSz_mod ws.length
  have hpk := (pk t []).isLt
  have hbz : bufSz ws.length < 2 ^ 64 := by omega
  have e1 := BitVec.toNat_sub (pk t []) (BitVec.ofNat 64 (bufSz ws.length))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbz] at e1
  have hbbN : (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat =
      (pk t []).toNat - bufSz ws.length := by
    simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb]; omega
  have hspN : s.regs.rsp.toBitVec.toNat = (pk t []).toNat - bufSz ws.length := by rw [hsp, hbbN]
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hspN]; omega
  have hsplit : memRegion y.lo ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 nd) nd ∗
          memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - nd - y.lo.toNat)) := by
    rw [← hsp, memRegion_split_below (n := 8) (by omega), ← hsub8,
      memRegion_split_below (r := s.regs.rsp.toBitVec - 8#64) (n := nd) (by omega)]
  have harea2 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine ⟨by rw [hsub8]; omega, by rw [hsub8]; omega, harea.2.2.within ?_⟩
    rw [BitVec.sub_self, BitVec.toNat_zero, hsub8]; omega
  have hstk0 : StackAt nd (s.regs.rsp.toBitVec - 8#64) := harea2.guard (by rw [hsub8]; omega)
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hra : RdOK (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length) (4 * ws.length) :=
    RdOK.of_wr (harea.2.2.within (by rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)]; omega))
  have hoff : (s.regs.r13.toBitVec + s.regs.rbx.toBitVec * 4#64 -
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).toNat = 4 * j := by
    rw [h13]
    have hb := (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.bb t ws.length).isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbx]
    omega
  have ha32 : a < 2 ^ 32 := hla.lt32 hwf
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
  refine wpS_sepExists (fun l => ?_)
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.wpS_pureL (fun ⟨h16, h24, h32⟩ => ?_)
  rw [hsplit]
  simp only [Fr, LocCells, Buf, KCells, ← ConLecheX86.Prove.F7.p32_eq]
  rw [← hbp]
  simp only [hS', hB']
  have hra' : RdOK s.regs.r13.toBitVec (4 * ws.length) := h13 ▸ hra
  have hbxl : s.regs.rbx.toBitVec.toNat < ws.length := by omega
  rw [← h13]
  xrun hk
  xcallHe hmk with (⟨σ.store, x.img, a, (ws.getD j 0#32).toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
    rw [← hS', ← hB']; exact hacc.1
  case hstk => exact hstk0
  case hargs =>
    refine ⟨hrep.1, decode_of_live hwf hla,
      decode_of_live hwf (hcs _ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.getD_mem hj)), ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = a
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax]; omega
    · show (BitVec.setWidth 64 (ws.getD s.regs.rbx.toBitVec.toNat 0#32)).toNat = (ws.getD j 0#32).toNat
      rw [hbx, BitVec.toNat_setWidth]
      have := (ws.getD j 0#32).isLt
      omega
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14,
      hends.2.2.2.1.trans h15, hends.2.2.2.2.1, Kept.intro⟩, end_any hm' (by xent)⟩))
  case hret =>
    intro s' _
    refine ConLecheX86.F2.Prove.F5.MkAppN.wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk', hok', hgr'⟩ := hφ
    dsimp only [afterCall, MachineData.noMem] at hmk' hgr'
    have hlc := hcs _ (ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.getD_mem hj)
    obtain ⟨hrep', hgeo', hext', hpads', hview, hah, hch, hlA⟩ :=
      ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mk_step hV hrep hla hlc hmk' hok' hgr'
    have hacc' := hacc.of_geom hgeo'
    have hwf' := hrep'.1.wf
    have hA32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := hlA.lt32 hwf'
    have hv' : LiveE st' v := hlv.ext hext'
    have hv32 : v < 2 ^ 32 := hlv.lt32 hwf
    obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (st'.viewE? v).isSome = true from hv')
    obtain ⟨htag, -, -, -, -⟩ := live_facts2 hok' htv
    have hv13 := live_units3 hok' htv
    obtain ⟨htagA, -, -, -, -⟩ := live_facts2 hok' hview
    have hA3 := live_units3 hok' hview
    have hB1 : RdOK s.regs.r15.toBitVec (4 * img'.us.length) := by rw [← hB']; exact RdOK.of_wr hacc'.1.2.1
    have hdv : l.w32.toNat < img'.us.length := by omega
    have hdA : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat < img'.us.length := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    have hdiA : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega
    have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at hφtop; omega
    have hStp' : ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Stp y { σ with store := st' } { x with img := img' } φ :=
      ⟨hrep', hgeo.trans hgeo', hext.trans hext', ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hpads hpads',
        hφy⟩
    have hcs' : ∀ c ∈ ws, LiveE st' c.toNat := fun c hc => (hcs c hc).ext hext'
    have hx1' : σ1.store.Ext st' := hx1.trans hext'
    have hsmall : ConLecheX86.F2.Prove.Kept.smallU img'.us s'.regs.rax.toBitVec.toNat = true := by
      have h5 := tag32u img'.us s'.regs.rax.toBitVec.toNat
      rw [htagA] at h5
      simp only [tagOf, BitVec.toNat_setWidth] at h5
      simp only [ConLecheX86.F2.Prove.Kept.smallU, Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hfinOf : j + 1 = ws.length →
        Red.mkAppNF2 v (ws.map BitVec.toNat) σ1 = .ok (s'.regs.rax.toBitVec.toNat, { σ with store := st' }) := by
      intro hj1
      rw [hinv, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.drop_cons_getD hj, List.drop_eq_nil_of_le (by omega),
        List.map_cons, List.map_nil, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_step _ hmk',
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_nil]
    have hPr : ∀ s₂ : MachineData, s₂.regs.rsp = s.regs.rsp → s₂.regs.rbp = s.regs.rbp →
        s₂.regs.r12.toBitVec.toNat = 0 → s₂.regs.r13 = s.regs.r13 → s₂.regs.r14 = s.regs.r14 →
        s₂.regs.r15 = s.regs.r15 → s₂.df = false → s₂.regs.rbx.toBitVec.toNat = s'.regs.rax.toBitVec.toNat →
        s₂.regs.rdi.toBitVec.toNat = s'.regs.rax.toBitVec.toNat → j + 1 = ws.length → 3 ≤ φ →
        ∀ ty b : Handle, st'.viewE? v = some (.lam ty b) →
        ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Pr W K L nua n y t { σ with store := st' } { x with img := img' }
          (φ - 3) 4611686018427387903 s'.regs.rax.toBitVec.toNat v ws s₂ := by
      intro s₂ e1 e2 e3 e4 e5 e6 e7 e8 e9 hj1 hφ3 ty b hvl
      obtain ⟨tv1, htv1⟩ := Option.isSome_iff_exists.mp (show (σ1.store.viewE? v).isSome = true from hlv1)
      obtain rfl : tv1 = .lam ty b := Option.some.inj ((hx1'.viewE? htv1).symm.trans hvl)
      obtain ⟨p1, p2, p3⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.spine_lam htv1
      obtain ⟨f1, f2, f3⟩ := hspA 0 v [] p1 p2 p3
      obtain ⟨g1, g2, g3⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.spine_step hext' hview hah f1 f2 f3
      have hw : ws.take j ++ [ws.getD j 0#32] = ws := by
        rw [← ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.take_succ_getD hj, List.take_of_length_le (by omega)]
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      refine ⟨f, { σ with store := st' }, { x with img := img' }, φ, hEnt, ⟨hHK _ _ _ happ (hfinOf hj1), hStp'⟩,
        by omega, ?_, e8, e9, by rw [e4]; exact h13, by unfold fuelTop at hφtop; omega, ?_, hbl⟩
      · refine ⟨hS14, hB15, hal, harea, hslk, hlimt, by show φ - 1 ≤ fuelTop; omega, by rw [e1]; exact hsp,
          by rw [e2]; exact hbp, e3, e5.trans h14, e6.trans h15, e7, Kept.intro, ?_, ?_, ?_, ?_, rfl,
          by show φ - 1 ≤ f + 1; omega, by show φ - 3 + 1 ≤ φ - 1; omega, fun _ _ _ => rfl, ?_, hrep',
          ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hacc', by simp, fun _ => rfl⟩
        · rw [← hsp]; exact hal0
        · rw [hbbN]; simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.yv]; omega
        · rw [hbbN]; omega
        · show 16 * 0 + 120 ≤ t.regs.rsp.toBitVec.toNat; omega
        · show (K y.fe (f + 1) y.e).whnfCore false y.a.d s'.regs.rax.toBitVec.toNat { σ with store := st' } = _
          rw [H.hKC, fuel_succ]
          rfl
      · refine ⟨hlA, hv', hcs', by omega, ?_, g2, ?_, ⟨a, _, hview⟩, ⟨ty, b, hvl⟩⟩
        · rw [g1]; congr 1; omega
        · rw [g3, List.nil_append]
          conv => rhs; rw [← hw]
          simp only [List.map_append, List.map_cons, List.map_nil]
    simp only [StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xrun hk
    ·
      rename_i hlt
      have hj1 : j + 1 < ws.length := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hbx, BitVec.toNat_ofNat, h16] at hlt
        omega
      xcut (.mk { σ with store := st' } σ1 { x with img := img' } φ v ws (j + 1) s'.regs.rax.toBitVec.toNat)
      · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | trivial, Kept.intro⟩, hStp', hHK, hacc', hbl, ?_,
          by first | rfl | trivial, h13, h12, hj1, happ, ?_, hcs', hlA, hv', hx1', hlv1, ?_⟩
        · show (s.regs.rbx.toBitVec + 1#64).toNat = j + 1
          rw [BitVec.toNat_add, hbx, BitVec.toNat_ofNat]; omega
        · rw [hinv, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.drop_cons_getD hj, List.map_cons,
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_step _ hmk']
        · intro k1 hd pre e1 e2 e3
          obtain ⟨f1, f2, f3⟩ := hspA k1 hd pre e1 e2 e3
          obtain ⟨g1, g2, g3⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.spine_step hext' hview hah f1 f2 f3
          refine ⟨by rw [g1, Nat.add_assoc], g2, ?_⟩
          rw [g3, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.take_succ_getD hj, List.map_append, List.map_cons,
            List.map_nil, List.append_assoc]
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
        refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
        rw [hsplit]
        simp only [Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
          TowerCell, ← ConLecheX86.Prove.F7.p32_eq]
        rw [← hbp, ← h13]
        simp only [hS', hB']
        xsep hm
      · omega
    ·
      rename_i hge _ _
      have hj1 : j + 1 = ws.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hbx, BitVec.toNat_ofNat, h16] at hge
        omega
      have hfin : Red.mkAppNF2 v (ws.map BitVec.toNat) σ1 = .ok (s'.regs.rax.toBitVec.toNat, { σ with store := st' }) := by
        rw [hinv, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.drop_cons_getD hj, List.drop_eq_nil_of_le (by omega),
          List.map_cons, List.map_nil, ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_step _ hmk',
          ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.mkAppN_nil]
      xcut (.nl { σ with store := st' } { x with img := img' } φ s'.regs.rax.toBitVec.toNat v ws)
      · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | trivial, Kept.intro⟩,
          ⟨hHK _ _ _ happ hfin, hStp'⟩, hacc', hdiA, ?_, hlA, hbl⟩
        show l.w32.toNat = v
        exact h32
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
        refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
        rw [hsplit]
        simp only [Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
          TowerCell, ← ConLecheX86.Prove.F7.p32_eq]
        rw [← hbp, ← h13]
        simp only [hS', hB']
        xsep hm
      · omega
    ·
      xend
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, by first | rfl | exact hdf, Kept.intro⟩,
        end_any hm (by xent)⟩
    ·
      rename_i hge _ h6 hf3 _
      have hj1 : j + 1 = ws.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hbx, BitVec.toNat_ofNat, h16] at hge
        omega
      rw [h32] at h6
      obtain ⟨ty, b, rfl⟩ := lam_of_tag (tag8u_eq htag (by decide) h6)
      have hφ3 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos3 hf3 hφ64
      xcut (.kwCall { σ with store := st' } { x with img := img' } (φ - 3) 4611686018427387903
        s'.regs.rax.toBitVec.toNat v ws)
      · exact hPr _ rfl rfl (by first | rfl | simp) rfl rfl rfl (by first | rfl | trivial)
          (by simp only [BitVec.toNat_setWidth]; omega) (by simp only [BitVec.toNat_setWidth]; omega) hj1 hφ3 ty b htv
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
        refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
        rw [hsplit]
        simp only [Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
          TowerCell, ← ConLecheX86.Prove.F7.p32_eq]
        rw [← hbp, ← h13]
        simp only [hS', hB']
        rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub3 hφ3 hφ64] at hm
        xsep hm
      · omega
    ·
      rename_i hge _ h6 hf3 he0 _
      have hj1 : j + 1 = ws.length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hbx, BitVec.toNat_ofNat, h16] at hge
        omega
      rw [h32] at h6
      obtain ⟨ty, b, rfl⟩ := lam_of_tag (tag8u_eq htag (by decide) h6)
      have hφ3 := ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_pos3 hf3 hφ64
      have hef : y.e = false := by
        cases he : y.e
        · rfl
        · rw [he] at he0; exact absurd he0 (by decide)
      xcut (.kwT2m { σ with store := st' } { x with img := img' } (φ - 3) 4611686018427387903
        s'.regs.rax.toBitVec.toNat v ws)
      · exact ⟨hPr _ rfl rfl (by first | rfl | simp) rfl rfl rfl (by first | rfl | trivial)
          (by simp only [BitVec.toNat_setWidth]; omega) (by simp only [BitVec.toNat_setWidth]; omega) hj1 hφ3 ty b htv,
          hef, hsmall⟩
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.MemB]
        refine sat_sepExists.2 ⟨l, sat_pure_sepConj.2 ⟨⟨h16, h24, h32⟩, ?_⟩⟩
        rw [hsplit]
        simp only [Fr, LocCells, Buf, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
          TowerCell, ← ConLecheX86.Prove.F7.p32_eq]
        rw [← hbp, ← h13]
        simp only [hS', hB']
        rw [ConLecheX86.Hand.Prove.F7.WhnfCoreUaBuf.fuel_sub3 hφ3 hφ64] at hm
        xsep hm
      · omega
    ·
      rename_i hu
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdiA, hsmall] at hu
      exact absurd hu (by decide)

end ConLecheX86.F2.Prove.F7.WhnfCore
