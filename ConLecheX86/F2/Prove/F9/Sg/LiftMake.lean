import ConLecheX86.F2.Prove.F9.Sg.LiftCheck
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheck

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## The state after a store function -/

theorem live_withSt {T : Tables2} (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C) {σ : DS A.C} {st' : Store}
    {h : Handle} (hw : st'.WF2) (hd : (st'.decodeE h).isSome) : LiveER A (withStR A σ st') h := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have e : stOR A (withStR A σ st') = st' := @id (stOR A (withStR A σ st') = st') (hL.sw _ _)
  exact live_of_dec hP (by rw [e]; exact hw) (by rw [e]; exact hE)

omit [XHost] in
theorem coreM_st {C : CoreI} {f : Store → Option (Handle × Store)} {σ : DS C} {h : Handle} {st' : Store}
    (hf : f (C.store σ.core) = some (h, st')) :
    liftC C (C.liftStore f) σ = .ok (h, { σ with core := C.withStore σ.core st' }) :=
  liftC_of (DivModPinModel.liftStore_ok hf)

/-! ## A store function over the concrete cells -/

/-- **A store function over the concrete cells, called from the arms' view.** -/
theorem make_lift {T : Tables2} {α β : Type} {sq : QSig T β} {mq : QX T → β → Option (Handle × Store)}
    {sig : ASigR A α Handle} {m : AArgsR A α → Except Exit (Handle × DS A.C)} {l : Int64} (hP : PinsCIR A T)
    (hL : DivModPin.CoreLaws A.C) (hc : (sC sq mq).Meets 0 l) (f : α → β) (hxc : ∀ a, sq.xcells (f a) = emp)
    (hxa : ∀ a, sq.xacc (f a)) (hres : sig.res = resHER A) (hneed : sq.need ≤ sig.need)
    (hregs : ∀ (y : AArgsR A α) (x : QX T) (t : MachineData), SplitAt A y x → sig.regs y t → sq.regs x (f y.a) t)
    (hm : ∀ (y : AArgsR A α) (x : QX T) (t : MachineData) (h : Handle) (st' : Store), SplitAt A y x → sig.regs y t →
      mq x (f y.a) = some (h, st') → m y = .ok (h, withStR A y.σ st') ∧ (st'.decodeE h).isSome) :
    (amCR A sig m).Meets 0 l := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hc ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hrg, hlo, hnd⟩ := hargs
  obtain ⟨⟨hA, -⟩, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [amCR, ACellsR]; xent)
  obtain ⟨x, F, hs, hV, hS, hB, hl, hqa, -, hmk⟩ := split_at hP y hlo hH
  refine ⟨⟨x, f y.a⟩, DeclCells y.S y.d ∗ F, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [amCR, sC, hxc, emp_sepConj, hl, ACellsR]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV)) ?_
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, hregs y x _ hs hrg, hs.rep, by
      rw [hl]; exact Nat.le_trans (Nat.add_le_add_left hneed _) hnd⟩
  · exact ⟨hqa hA, hxa _, by rw [hl]; exact hsa⟩
  · intro s _
    simp only [sC, hxc, emp_sepConj, hl]
    rw [sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hms, hrep', heq⟩ => ?_
    obtain ⟨g', hent, hg, -, -⟩ := hmk x' hms hrep'
    obtain ⟨hmod, hdec⟩ := hm y x _ _ _ hs hrg heq
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s) s.regs.rax.toBitVec.toNat
      (withStR A y.σ x'.st) g' hmod (by rw [hres]; exact ⟨rfl, live_withSt hP hL hrep'.img.wf2 hdec⟩) hg)
    unfold ACellsR
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
    ac_rfl

/-- **`subst_const0`** at the arms' form. -/
theorem substA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C)
    (hc : (substConst0C T).Meets 0 l) : (substA A).Meets 0 l := by
  refine make_lift (sq := sigSC0 T) hP hL hc (fun a => ⟨a.n, a.r, a.e⟩) (fun _ => rfl) (fun _ => trivial) rfl
    (Nat.zero_le _) ?_ ?_
  · intro y x t hs hr
    obtain ⟨h1, h2, h3, hn, hrl, he⟩ := hr
    refine ⟨h1, h2, h3, A.live_lt hn.1, A.live_lt hrl.1, ?_, ?_⟩
    · rw [hs.st]; exact hP.live_mp y.σ y.a.e he.1
    · rw [hs.st]; exact enode_of_isSome hrl.2
  · intro y x t h st' hs hr heq
    obtain ⟨-, -, -, hn, hrl, he⟩ := hr
    have hw := hs.rep.img.wf2
    obtain ⟨N, hN⟩ := dec_of_nnode (st := x.st) hw (by rw [hs.st]; exact hn.2)
    obtain ⟨Rv, hRv⟩ := Option.isSome_iff_exists.mp (show (x.st.decodeE y.a.r).isSome by rw [hs.st]; exact hrl.2)
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (show (x.st.decodeE y.a.e).isSome by rw [hs.st]; exact he.2)
    obtain ⟨-, hd⟩ := ConLecheX86.Link.NatPins.substConst0H_specF2 y.a.e hw.toWF hN hRv hE heq
    refine ⟨?_, by rw [hd]; rfl⟩
    refine coreM_st (f := fun st => NatPins.substConst0HF2 y.a.n y.a.r st y.a.e) ?_
    rw [← @id (x.st = A.C.store y.σ.core) hs.st]
    exact heq

/-! ## The makers -/

/-- **`st_mk_fvar`** at the arms' form. -/
theorem fvarA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C)
    (hMF : DmCertCheck.MkFQ T) (hc : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 l) :
    (fvarA A).Meets 0 l := by
  refine Contract.Meets.refine hc ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hrg, hlo, -⟩ := hargs
  obtain ⟨⟨hA, -⟩, -⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [fvarA, amCR, ACellsR]; xent)
  obtain ⟨x1, gi, Fr, hV, hst, -, himgs, hacc1, hafter⟩ :=
    DmCertCheck.fvar_view hP hMF y.S y.B y.σ y.g y.lo hlo hH
  obtain ⟨-, hSA, hGA⟩ := hacc1 hA
  refine ⟨⟨x1.st, x1.img, gi, y.a.1, y.a.2⟩,
    ConLecheX86.Prove.F9.PinsB.HCells y.S x1.hs ∗ Fr ∗ DeclCells y.S y.d ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_,
    ⟨himgs, by rw [hst]; exact hrg.2.2.2, hrg.1, hrg.2.1⟩, ?_, ?_, fun _ _ => trivial, fun _ _ h => h.1⟩
  · simp only [fvarA, amCR, ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, ACellsR]
    rw [h14, h15]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV)) ?_
    exact Entails.of_eq (by ac_rfl)
  · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x1.img ∧ GenAcc gi
    rw [h14, h15]; exact ⟨hSA, hGA⟩
  · intro s
    simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
    rw [h14, h15, sepExists_sepConj]
    refine sepExists_elim fun st' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun img' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmk, hok, hgok, hpay, hgr, hbase, hlg, hfr, hpd⟩ => ?_
    obtain ⟨g2, hent, hg, -, -⟩ := hafter y.a.1 y.a.2 _ st' img' g' hmk hok hgok hpay hgr hbase hlg
      (hfr 2 (List.mem_singleton_self _)) hpd
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE y.a.2).isSome by rw [hst]; exact hrg.2.2.2)
    obtain ⟨-, -, hd⟩ := ConLecheX86.Link.internFVar2_spec_WF2 himgs.1.wf2 hE (ConLecheX86.Link.mkFVar2_ok hmk).2
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s) s.regs.rax.toBitVec.toNat
      (withStR A y.σ st') g2 ?_ ⟨rfl, live_withSt hP hL hok.wf2 (by rw [hd]; rfl)⟩ hg)
    · unfold ACellsR
      refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
      ac_rfl
    · refine coreM_st (f := fun st => st.mkFVar2 y.a.1 y.a.2) ?_
      rw [← @id (x1.st = A.C.store y.σ.core) hst]
      exact hmk

/-- **`st_mk_app`** at the arms' form. -/
theorem appA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C) (hTK : TablesKeep2 T)
    (hMQ : DmCertCheck.MkQ T) (hc : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 l) : (appA A).Meets 0 l := by
  refine Contract.Meets.refine hc ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hrg, hlo, -⟩ := hargs
  obtain ⟨⟨hA, -⟩, -⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [appA, amCR, ACellsR]; xent)
  obtain ⟨x1, Fr, hV, hst, himg, hacc1, hafter⟩ := DmCertCheck.app_view hP hTK hMQ y.S y.B y.σ y.g y.lo hlo hH
  have hSA := hacc1 hA
  refine ⟨⟨x1.st, x1.img, y.a.1, y.a.2⟩,
    Fr ∗ DeclCells y.S y.d ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_,
    ⟨himg, by rw [hst]; exact hrg.2.2.1.2, by rw [hst]; exact hrg.2.2.2.2, hrg.1, hrg.2.1⟩, ?_, ?_,
    fun _ _ => trivial, ?_⟩
  · simp only [appA, amCR, ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, ACellsR]
    rw [h14, h15]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV)) ?_
    exact Entails.of_eq (by ac_rfl)
  · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x1.img
    rw [h14, h15]; exact hSA
  · intro s
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
    rw [h14, h15, sepExists_sepConj]
    refine sepExists_elim fun st' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun img' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmk, hok, hgr⟩ => ?_
    obtain ⟨g2, hent, hg, -, -⟩ := hafter y.a.1 y.a.2 _ st' img' hmk hok hgr
    obtain ⟨Ef, hEf⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE y.a.1).isSome by rw [hst]; exact hrg.2.2.1.2)
    obtain ⟨Ea, hEa⟩ := Option.isSome_iff_exists.mp (show (x1.st.decodeE y.a.2).isSome by rw [hst]; exact hrg.2.2.2.2)
    obtain ⟨-, -, hd⟩ := ConLecheX86.Link.mkApp2_spec_WF2 himg.wf2 hEf hEa hmk
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s) s.regs.rax.toBitVec.toNat
      (withStR A y.σ st') g2 ?_ ⟨rfl, live_withSt hP hL hok.wf2 (by rw [hd]; rfl)⟩ hg)
    · unfold ACellsR
      refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
      ac_rfl
    · refine coreM_st (f := fun st => st.mkApp2 y.a.1 y.a.2) ?_
      rw [← @id (x1.st = A.C.store y.σ.core) hst]
      exact hmk
  · intro a s h
    obtain ⟨ha, -, e14, e15, hdf, hk⟩ := h
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, e14, e15, hdf, hk⟩

end

end ConLecheX86.F2.Prove.F9.Sg
