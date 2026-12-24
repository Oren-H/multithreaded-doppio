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
open ConLecheX86.F2.Prove.F9.Uc.CrForm (CArgs TopCells HNames HWk)
open ConLecheX86.Prove.F9.Resolve (EArg unresClass stopLabel)
open ConLecheX86.F2.Prove.F9.Resolve (cvResolveKR cvResolveBaseR cvResolveDCR)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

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
theorem pre_eq_cvR (L : UcLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t : MachineData) :
    (cvResolveDCR T nd).pre a t = (cvCR.pre (cOf T L a) t ∗ restU T L a) := by
  simp only [cvResolveDCR, cvResolveBaseR, ConLecheX86.F2.Prove.F7.rmC, cvCR, TopCells, F2.Prove.F9.Cr.TopCells,
    cOf, restU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, L.cells, L.env.cells]
  simp only [sepConj_assoc]
  ac_nf

/-- **The cells of the image and the memo the callee left**, in the knot's form and in the cells form. -/
theorem cells_eqR (L : UcLink T.V) (a : KArgs T.V EArg) (st' : Store) (img' : StoreImg2)
    (g : BitVec 32) (w : List (BitVec 64)) (f : Nat) (rsp : BitVec 64) :
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B { cPut T L a g w with img := img' } ∗
        KnotWords a.S a.lim f a.e ∗ emp ∗ memRegion a.lo (rsp.toNat - a.lo.toNat))
      = (TopCells { cOf T L a with st := st', img := img' } g w f rsp ∗ restU T L a) := by
  simp only [cOf, cPut, restU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, TopCells,
    F2.Prove.F9.Cr.TopCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell,
    L.cells, L.env.cells, L.put_rest, L.put_lit, L.put_wb, L.put_gen, L.put_walk]
  simp only [sepConj_assoc]
  ac_nf

/-- **`cv_resolve`'s post, re-packed.** The model state is the one `cvResolveKR` leaves: at a boundary view the
store `resMarkH` left, under an overlay the state at the call. The image is the one the callee wrote, with the
generation, the memo and the fuel word it left (`cPut`). -/
theorem post_cvR (L : UcLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t s : MachineData)
    (hcr : constsResolveH a.σ.store a.fe (natLitH a.σ.store a.fe a.fe.wk) (litFlagsH a.σ.store a.fe a.fe.wk) a.a.e =
        some true →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I a.fe a.a.e a.σ = .ok (true, a.σ))
    (hmk : ∀ (st' : Store) (img' : StoreImg2),
      resMarkH a.σ.store a.fe (natLitH a.σ.store a.fe a.fe.wk) (litFlagsH a.σ.store a.fe a.fe.wk) a.a.e =
        some (true, st') →
      StoreImgOK2 st' img' → FreshWords a.σ.store a.x.img img' →
      KRep T.V a.fe { a.x with img := img' } { a.σ with store := st' })
    (hrep : KRep T.V a.fe a.x a.σ) :
    (cvCR.post (cOf T L a) t s ∗ restU T L a) ⊢ (cvResolveDCR T nd).post a t s := by
  have hw := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  intro hp hh
  simp only [cvCR, sepExists_sepConj_left] at hh
  obtain ⟨st', img', g, w, f, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), pure_sepConj] at hh
  obtain ⟨⟨hmark, himg, hfw, hlen, hstp, hf⟩, hh⟩ := hh
  rw [← cells_eqR T L a st' img' g w f t.regs.rsp.toBitVec] at hh
  have hsp := storePut_of_mark hmark hfw
  have hk := hmk st' img' hmark himg hfw
  simp only [cvResolveDCR, cvResolveBaseR, ConLecheX86.F2.Prove.F7.rmC]
  refine ⟨(), { a.σ with store := st' }, { cPut T L a g w with img := img' }, f, ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨?_, trivial, ?_, ?_, ext_of_res (resMarkH_res hmark), hf,
    ConLecheX86.F2.Compose.Bridge.Kept.storePut_pads hsp⟩, hh⟩
  ·
    by_cases hb : a.fe.ovl = []
    · simp only [cvResolveKR, hb, List.isEmpty_nil, ite_true]
      simp only [cOf] at hmark
      rw [hmark]
    · have hE : a.fe.ovl.isEmpty = false := by
        cases hv : a.fe.ovl with
        | nil => exact absurd hv hb
        | cons _ _ => rfl
      simp only [cOf] at hmark
      rw [resMarkH_ovl hb] at hmark
      obtain ⟨b, hb', he⟩ := Option.map_eq_some_iff.1 hmark
      cases he
      simp only [cvResolveKR, hE, Bool.false_eq_true, ite_false, bind, StateT.bind, hcr hb']
      rfl
  · exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1,
      L.put_ok a.fe img' a.x.kept { a.σ with store := st' } g w hk.2.2.2.2 hlen hstp⟩
  · exact ⟨ConLecheX86.F2.Compose.Bridge.Kept.geom_of_put hsp, T.V.tGeom_refl _, rfl, rfl,
      L.put_geom a.x.kept g w hlen hw⟩

/-! ## The bridge -/

theorem cvResolveDCR_of_cvCR {nd : Nat} (L : UcLink T.V) (hnd : 96 ≤ nd)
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
  have hargs' : cvCR.args (cOf T L a) t.noMem :=
    ⟨args_of T L hnd a t.noMem h14 h15 hdi hlive hrep hφ hslack hneed hsorry, hres a.fe a.x a.σ hrep⟩
  have hacc' : cvCR.acc (cOf T L a) t.noMem :=
    acc_of T L a t.noMem hka harea (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  have e1 : (cvResolveDCR T nd).pre a t.noMem ∗ R ⊢
      cvCR.pre (cOf T L a) t.noMem ∗ (restU T L a ∗ R) := by
    rw [← sepConj_assoc]
    exact sepConj_mono_left (by rw [pre_eq_cvR T L nd a t.noMem]; exact entails_refl _)
  refine hC.use (x := cOf T L a) (R := restU T L a ∗ R)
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
