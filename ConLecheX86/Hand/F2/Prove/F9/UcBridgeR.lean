import ConLecheX86.F2.Prove.F9.UcBridge
import ConLecheX86.Hand.F2.Prove.F9.UcTopSpecR
import ConLecheX86.Hand.F2.Prove.F9.ResolveCR
import ConLecheX86.F2.Compose.Bridge.KeptPut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (CArgs GArgs TopCells HNames HWk)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.Prove.F9.Resolve (EArg unresClass stopLabel)
open ConLecheX86.F2.Prove.F9.Resolve (cvResolveKR cvResolveBaseR cvResolveDCR)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

structure CvLink [XHost] (V : ConLecheX86.F2.Prove.F7.KView) extends UcLink V where
  num : V.Kept → NumSt
  num_ok : ∀ k, NumOK (num k)
  restN : BitVec 64 → BitVec 64 → V.Kept → SepProp
  rest_num : ∀ S B k, toUcLink.rest S B k = restN S B k ∗ (NumCells S (num k) ∗ memRegion (S + 3920#64) 8)
  putN : (k : V.Kept) → (c : NumSt) → NumOK c → V.Kept
  putN_restN : ∀ S B k g w c h, restN S B (putN (toUcLink.put k g w) c h) = restN S B k
  putN_num : ∀ k c h, num (putN k c h) = c
  putN_lit : ∀ k c h, toUcLink.lit (putN k c h) = toUcLink.lit k
  putN_wb : ∀ k c h, toUcLink.wb (putN k c h) = toUcLink.wb k
  putN_gen : ∀ k c h, toUcLink.gen (putN k c h) = toUcLink.gen k
  putN_walk : ∀ k c h, toUcLink.walk (putN k c h) = toUcLink.walk k
  accN : ∀ S B k, V.keptAcc S B k → NumAcc S
  putN_ok : ∀ fe im k σ c h, V.keptOK fe im k σ → V.keptOK fe im (putN k c h) σ
  putN_geom : ∀ k k' c h, V.keptGeom k k' → V.keptGeom k (putN k' c h)

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

def gOf (L : CvLink T.V) (a : KArgs T.V EArg) : GArgs := { cOf T L.toUcLink a with nst := L.num a.x.kept }

def restV (L : CvLink T.V) (a : KArgs T.V EArg) : SepProp :=
  T.V.T.cells a.S a.x.tv ∗ L.restN a.S a.B a.x.kept ∗ TowerCell a.S a.e

def gPut (L : CvLink T.V) (a : KArgs T.V EArg) (g : BitVec 32) (w : List (BitVec 64)) (c : NumSt) (h : NumOK c) : KImg T.V :=
  { a.x with kept := L.putN (L.put a.x.kept g w) c h }

/-! ## The store and image after the walk -/

omit [XHost] in
/-- `resMarkH` changes the store's R set only. -/
theorem resMarkH_res {st st' : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} {b : Bool}
    (hr : resMarkH st V lN lS h = some (b, st')) : st' = { st with res := st'.res } := by
  unfold resMarkH at hr
  split at hr
  · obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 hr
    cases hp
    rfl
  · obtain ⟨b', -, hp⟩ := Option.map_eq_some_iff.1 hr
    cases hp
    rfl

omit [XHost] in
/-- A change of the R set only extends the store. -/
theorem ext_of_res {st st' : Store} (h : st' = { st with res := st'.res }) : st.Ext st' := by
  rw [h]
  exact ⟨fun _ _ hh => hh, Nat.le_refl _, rfl, rfl⟩

omit [XHost] in
/-- The walk's change of the store and the image is a kept put's (`StorePut`). -/
theorem storePut_of_mark {st st' : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} {b : Bool} {img img' : StoreImg2}
    (hr : resMarkH st V lN lS h = some (b, st')) (hfw : FreshWords st img img') :
    ConLecheX86.F2.Compose.Bridge.Kept.StorePut st st' img img' :=
  ⟨resMarkH_res hr, hfw.1, ConLecheX86.F2.Compose.Bridge.Kept.putWords_of_freshW hfw.2⟩

/-! ## The pre, the entry facts and the cells after the call -/

/-- **The knot's cells are the cells form's plus the rest.** -/
theorem pre_eq_cvR (L : CvLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t : MachineData) :
    (cvResolveDCR T nd).pre a t = (cvCR.pre (gOf T L a) t ∗ restV T L a) := by
  simp only [cvResolveDCR, cvResolveBaseR, ConLecheX86.F2.Prove.F7.rmC, cvCR, CvCells, TopCells, F2.Prove.F9.Cr.TopCells,
    gOf, cOf, restV, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, L.cells, L.rest_num, L.env.cells]
  generalize NumCells a.S (L.num a.x.kept) = N0
  simp only [sepConj_assoc]
  ac_nf

theorem cells_eqR (L : CvLink T.V) (a : KArgs T.V EArg) (st' : Store) (img' : StoreImg2)
    (g : BitVec 32) (w : List (BitVec 64)) (c : NumSt) (h : NumOK c) (f : Nat) (rsp : BitVec 64) :
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B { gPut T L a g w c h with img := img' } ∗
        KnotWords a.S a.lim f a.e ∗ emp ∗ memRegion a.lo (rsp.toNat - a.lo.toNat))
      = (CvCells { gOf T L a with st := st', img := img' } g w f c rsp ∗ restV T L a) := by
  simp only [gOf, cOf, gPut, restV, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, CvCells, TopCells,
    F2.Prove.F9.Cr.TopCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell,
    L.cells, L.rest_num, L.env.cells, L.putN_restN, L.putN_num, L.putN_lit, L.putN_wb, L.putN_gen, L.putN_walk, L.put_lit, L.put_wb, L.put_gen, L.put_walk]
  generalize NumCells a.S c = N0
  simp only [sepConj_assoc]
  ac_nf

theorem post_cvR (L : CvLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t s : MachineData)
    (hcr : constsResolveH a.σ.store a.fe (natLitH a.σ.store a.fe a.fe.wk) (litFlagsH a.σ.store a.fe a.fe.wk) a.a.e =
        some true →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I a.fe a.a.e a.σ = .ok (true, a.σ))
    (hmk : ∀ (st' : Store) (img' : StoreImg2),
      resMarkH a.σ.store a.fe (natLitH a.σ.store a.fe a.fe.wk) (litFlagsH a.σ.store a.fe a.fe.wk) a.a.e =
        some (true, st') →
      StoreImgOK2 st' img' → FreshWords a.σ.store a.x.img img' →
      KRep T.V a.fe { a.x with img := img' } { a.σ with store := st' })
    (hrep : KRep T.V a.fe a.x a.σ) :
    (cvCR.post (gOf T L a) t s ∗ restV T L a) ⊢ (cvResolveDCR T nd).post a t s := by
  have hw := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  intro hp hh
  simp only [cvCR, sepExists_sepConj_left] at hh
  obtain ⟨st', img', g, w, f, c, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), pure_sepConj] at hh
  obtain ⟨⟨hmark, himg, hfw, hlen, hstp, hf, hc⟩, hh⟩ := hh
  rw [← cells_eqR T L a st' img' g w c hc f t.regs.rsp.toBitVec] at hh
  have hsp := storePut_of_mark hmark hfw
  have hk := hmk st' img' hmark himg hfw
  simp only [cvResolveDCR, cvResolveBaseR, ConLecheX86.F2.Prove.F7.rmC]
  refine ⟨(), { a.σ with store := st' }, { gPut T L a g w c hc with img := img' }, f, ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨?_, trivial, ?_, ?_, ext_of_res (resMarkH_res hmark), hf,
    ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hsp⟩, hh⟩
  ·
    by_cases hb : a.fe.ovl = []
    · simp only [cvResolveKR, hb, List.isEmpty_nil, ite_true]
      simp only [gOf, cOf] at hmark
      rw [hmark]
    · have hE : a.fe.ovl.isEmpty = false := by
        cases hv : a.fe.ovl with
        | nil => exact absurd hv hb
        | cons _ _ => rfl
      simp only [gOf, cOf] at hmark
      rw [resMarkH_ovl hb] at hmark
      obtain ⟨b, hb', he⟩ := Option.map_eq_some_iff.1 hmark
      cases he
      simp only [cvResolveKR, hE, Bool.false_eq_true, ite_false, bind, StateT.bind, hcr hb']
      rfl
  · exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
      L.putN_ok _ _ _ _ c hc (L.put_ok a.fe img' a.x.kept { a.σ with store := st' } g w hk.2.2.2.2 hlen hstp)⟩
  · exact ⟨ConLecheX86.F2.Compose.Bridge.Kept.geom_of_put hsp, T.V.tGeom_refl _, rfl, rfl,
      L.putN_geom _ _ c hc (L.put_geom a.x.kept g w hlen hw)⟩

/-! ## The bridge -/

theorem cvResolveDCR_of_cvCR {nd : Nat} (L : CvLink T.V) (hnd : 112 ≤ nd)
    (hrun : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState) (h : Handle) (b : Bool),
      KRep T.V fe x σ → LiveE σ.store h →
      constsResolveH σ.store fe (ConLecheX86.Model.natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ))
    (hmark : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState) (h : Handle) (st' : Store) (img' : StoreImg2),
      KRep T.V fe x σ → LiveE σ.store h →
      resMarkH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some (true, st') →
      StoreImgOK2 st' img' → FreshWords σ.store x.img img' →
      KRep T.V fe { x with img := img' } { σ with store := st' })
    (hres : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe)
    (hC : cvCR.Meets 0 (Kraken.Labels.label! "cv_resolve")) :
    (cvResolveDCR T nd).Meets 0 (Kraken.Labels.label! "cv_resolve") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, -, hslack, hneed⟩, hsorry⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hargs' : cvCR.args (gOf T L a) t.noMem :=
    ⟨args_of T L.toUcLink (Nat.le_trans (by decide) hnd) a t.noMem h14 h15 hdi hlive hrep hφ hslack hneed hsorry, hres a.fe a.x a.σ hrep, L.num_ok _,
      Nat.le_trans (Nat.add_le_add_left hnd _) hneed⟩
  have hacc' : cvCR.acc (gOf T L a) t.noMem :=
    ⟨acc_of T L.toUcLink a t.noMem hka harea (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1, L.accN a.S a.B a.x.kept hka.2.2.2.2⟩
  have e1 : (cvResolveDCR T nd).pre a t.noMem ∗ R ⊢
      cvCR.pre (gOf T L a) t.noMem ∗ (restV T L a ∗ R) := by
    rw [← sepConj_assoc]
    exact sepConj_mono_left (by rw [pre_eq_cvR T L nd a t.noMem]; exact entails_refl _)
  refine hC.use (x := gOf T L a) (R := restV T L a ∗ R)
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hargs' hacc' hstk ?_
  intro st hout
  apply Eventually.done
  rcases hout with ⟨hpc, hret, hkept, -⟩ | ⟨hend, hmem⟩
  · left
    obtain ⟨h1, h2, h3, hmr⟩ := hret
    refine ⟨hpc, ⟨h1, h2, h3, ?_⟩, hkept, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => Std.ExtHashMap.sep_mono
      (fun _ h => h) (fun _ hm2 => ?_) hm') hmr
    refine SepProp.Satisfies.mono ?_ hm2
    rw [← sepConj_assoc]
    exact sepConj_mono_left
      (post_cvR T L nd a t.noMem st.data.noMem (hrun a.fe a.x a.σ a.a.e true hrep hlive)
        (fun st' img' => hmark a.fe a.x a.σ a.a.e st' img' hrep hlive) hrep)
  · right
    refine ⟨hend.1, ?_⟩
    refine SepProp.Satisfies.mono ?_ hmem
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.F2.Prove.F9.Uc
