import ConLecheX86.F2.Prove.F9.Sg.Reads
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.DivModPinGCallsR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## Handles -/

omit [XHost] in
/-- A handle that decodes to a term is an expression node. -/
theorem enode_of_isSome {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : ∃ v, st.node? h = some (.e v) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨v, hv⟩ := ConLecheX86.Link.dE_view hE
  exact ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

omit [XHost] in
/-- A handle that decodes to a name is a name node. -/
theorem nnode_of_dec {st : Store} {h : Handle} {N : Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  obtain ⟨v, hv⟩ := ConLecheX86.Link.dN_view hd
  exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

omit [XHost] in
/-- A name node of a well-formed store decodes. -/
theorem dec_of_nnode {st : Store} (hw : st.WF2) {h : Handle} (hn : ∃ v, st.node? h = some (.n v)) :
    ∃ N, st.decodeN h = some N := by
  obtain ⟨v, hv⟩ := hn
  exact Option.isSome_iff_exists.mp
    (ConLecheX86.Link.decodeN_isSome_of_view hw.toWF (ConLecheX86.Link.viewN_of_node hv))

/-! ## The split of a call's view -/

/-- **What a call's opened view is**: the ghost `x` of the concrete cells stands for the call's store and view. -/
structure SplitAt {T : Tables2} {α : Type} (A : ArmsIR) (y : AArgsR A α) (x : QX T) : Prop where
  st : x.st = stOR A y.σ
  V : x.V = fvxR A y
  rep : QRep x
  res : x.V.ovl = [] → ConLecheX86.Link.ResOK x.env x.st

/-- The environment of the opened view is the view's decode. -/
theorem SplitAt.dec {T : Tables2} {α : Type} {y : AArgsR A α} {x : QX T} (h : SplitAt A y x) :
    (fvxR A y).decode (stOR A y.σ) = some x.env := by
  have h1 := h.rep.okv.decode
  rw [h.st, h.V] at h1
  exact h1

/-- The literal flags of the view are those of the opened view's environment. -/
theorem SplitAt.fl {T : Tables2} {α : Type} {y : AArgsR A α} {x : QX T} (h : SplitAt A y x) {fl : LitFl}
    (hf : FlOK (stOR A y.σ) (fvxR A y) fl) : fl = litFlOf x.env := by
  obtain ⟨env, he, hf⟩ := hf
  rw [h.dec] at he
  rw [hf, Option.some.inj he]

/-- The view opened. -/
theorem split_at {T : Tables2} {α : Type} (hP : PinsCIR A T) (y : AArgsR A α) (hlo : A.LoOK y.g y.lo)
    (hH : VHeldR A y.S y.B y.σ y.g) :
    ∃ (x : QX T) (F : SepProp), SplitAt A y x ∧ (A.V y.S y.B y.σ y.g ⊢ QCells x ∗ F) ∧
      x.S = y.S ∧ x.B = y.B ∧ x.lo = y.lo ∧ (A.Acc y.S y.B → QAcc x) ∧
      (∀ x' : QX T, CheckStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V y.S y.B y.σ g') ∧ A.Grows y.σ y.g y.σ g' ∧ A.fv y.σ g' = A.fv y.σ y.g ∧
          A.LoOK g' y.lo) ∧
      (∀ x' : QX T, MakeStep x x' → QRep x' →
        ∃ g', (QCells x' ∗ F ⊢ A.V y.S y.B (withStR A y.σ x'.st) g') ∧
          A.Grows y.σ y.g (withStR A y.σ x'.st) g' ∧ A.fv (withStR A y.σ x'.st) g' = A.fv y.σ y.g ∧
          A.LoOK g' y.lo) := by
  obtain ⟨x, F, hV, hS, hB, hst, hv, hl, hrep, hacc, hck, hmk⟩ := hP.split y.S y.B y.σ y.g y.lo hlo hH
  refine ⟨x, F, ⟨hst, hv, hrep, fun hov => ?_⟩, hV, hS, hB, hl, hacc, hck, hmk⟩
  have h1 := hrep.okv
  rw [hst, hv] at h1
  rw [hv] at hov
  rw [hst]
  exact hP.res y.S y.B y.σ y.g hH x.env h1 hov

/-- The post of an `amCR` contract from its parts. -/
theorem amCR_post {α β : Type} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)}
    {y : AArgsR A α} {t s : MachineData} (v : β) (σ' : DS A.C) (g' : A.G)
    (hm : m y = .ok (v, σ')) (hr : sig.res v σ' s) (hg : A.Grows y.σ y.g σ' g') :
    (ACellsR A y.S y.B y.d σ' g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (amCR A sig m).post y t s :=
  fun hh hp => ⟨v, (σ', g'), pure_intro ⟨hm, hr, hg⟩ hh hp⟩

omit [XHost] in
/-- The answer `rax = 1 / 0` as a 32-bit test. -/
theorem resZ_of_resB {σ' : Type} (x : σ') {b : Bool} {s : MachineData} (h : ConLecheX86.Prove.F9.PinsC.resB b s) :
    resZ b x s := by
  unfold ConLecheX86.Prove.F9.PinsC.resB at h
  unfold resZ
  rw [h]
  cases b <;> decide

/-! ## A check -/

/-- **A check over the concrete cells, called from the arms' view**: the state is unchanged, the answer is the arms'
model's. -/
theorem check_lift {T : Tables2} {α β : Type} {sq : QSig T β} {mq : QX T → β → Option Bool}
    {sig : ASigR A α Bool} {m : AArgsR A α → Except Exit (Bool × DS A.C)} {l : Int64} (hP : PinsCIR A T)
    (hc : (qC sq mq).Meets 0 l) (f : α → β) (hxc : ∀ a, sq.xcells (f a) = emp) (hxa : ∀ a, sq.xacc (f a))
    (hres : sig.res = resZ) (hneed : sq.need ≤ sig.need)
    (hregs : ∀ (y : AArgsR A α) (x : QX T) (t : MachineData), SplitAt A y x → sig.regs y t → sq.regs x (f y.a) t)
    (hm : ∀ (y : AArgsR A α) (x : QX T) (t : MachineData) (b : Bool), SplitAt A y x → sig.regs y t →
      mq x (f y.a) = some b → m y = .ok (b, y.σ)) :
    (amCR A sig m).Meets 0 l := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hc ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hrg, hlo, hnd⟩ := hargs
  obtain ⟨⟨hA, -⟩, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [amCR, ACellsR]; xent)
  obtain ⟨x, F, hs, hV, hS, hB, hl, hqa, hck, -⟩ := split_at hP y hlo hH
  refine ⟨⟨x, f y.a⟩, DeclCells y.S y.d ∗ F, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [amCR, qC, hxc, emp_sepConj, hl, ACellsR]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV)) ?_
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, hregs y x _ hs hrg, hs.rep, by
      rw [hl]; exact Nat.le_trans (Nat.add_le_add_left hneed _) hnd⟩
  · exact ⟨hqa hA, hxa _, by rw [hl]; exact hsa⟩
  · intro s hr
    obtain ⟨b, hb, hrb⟩ := hr
    simp only [qC, hxc, emp_sepConj, hl]
    rw [sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hcs, hrep'⟩ => ?_
    obtain ⟨g', hent, hg, -, -⟩ := hck x' hcs hrep'
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s) b y.σ g' (hm y x _ b hs hrg hb)
      (by rw [hres]; exact resZ_of_resB _ hrb) hg)
    unfold ACellsR
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
    ac_rfl

omit [XHost] in
/-- A run of the core that leaves its state as it is leaves the arms' state as it is. -/
theorem coreM_ro {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {v : α} (h : m σ.core = .ok (v, σ.core)) :
    liftC C m σ = .ok (v, σ) := liftC_of h

/-! ## `pin_term_guard`, `consts_resolve`, `nat_shape` -/

/-- **`pin_term_guard`** at the arms' form. -/
theorem termGuardA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hc : (termGuardC T).Meets 0 l) :
    (termGuardA A).Meets 0 l := by
  refine check_lift (sq := sigE T) hP hc EFl.e (fun _ => rfl) (fun _ => trivial) rfl (Nat.le_refl _) ?_ ?_
  · intro y x t hs hr
    refine ⟨hr.1, ?_⟩
    rw [hs.st]; exact enode_of_isSome hr.2.1.2
  · intro y x t b hs hr hb
    refine coreM_ro ?_
    rw [← hs.V]
    exact DivModPinModel.termGuardH_of x hs.st.symm hs.rep.img.wf2 hs.rep.okv hs.res (hs.fl hr.2.2) hb

/-- **`consts_resolve`** at the arms' form. -/
theorem resolvesA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hc : (crC T).Meets 0 l) :
    (resolvesA A).Meets 0 l := by
  refine check_lift (sq := sigE T) hP hc EFl.e (fun _ => rfl) (fun _ => trivial) rfl (Nat.le_refl _) ?_ ?_
  · intro y x t hs hr
    refine ⟨hr.1, ?_⟩
    rw [hs.st]; exact enode_of_isSome hr.2.1.2
  · intro y x t b hs hr hb
    refine coreM_ro ?_
    rw [← hs.V]
    exact DivModPinModel.constsResolveH_of x hs.st.symm hs.rep.img.wf2 hs.rep.okv hs.res (hs.fl hr.2.2) hb

/-- **`nat_shape`** at the arms' form. -/
theorem natShapeA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T) (hc : (natShapeC T).Meets 0 l) :
    (natShapeA A).Meets 0 l := by
  refine check_lift (sq := sigNS T) hP hc id (fun _ => rfl) (fun _ => trivial) rfl
    (Nat.le_of_ble_eq_true rfl) ?_ ?_
  · intro y x t hs hr
    refine ⟨hr.1, ?_, hr.2.2⟩
    rw [hs.st]; exact hr.2.1.2
  · intro y x t b hs hr hb
    have e : natShapeV (stOR A y.σ) (fvxR A y) y.a.n y.a.kd y.a.t y.a.lp = b := by
      rw [← hs.st, ← hs.V]
      exact Option.some.inj hb
    show Except.ok (natShapeV (stOR A y.σ) (fvxR A y) y.a.n y.a.kd y.a.t y.a.lp, y.σ) = _
    rw [e]

/-! ## The pure tests of the environment -/

/-- The run's own test of the environment is con-leche's at the environment of the opened view. -/
theorem envTest_at {T : Tables2} {α : Type} {y : AArgsR A α} {x : QX T} (hs : SplitAt A y x) (f : Env → Bool) :
    coreM A (envTestH A.C (fvxR A y) f) y.σ = .ok (f x.env, y.σ) := by
  refine coreM_ro ?_
  simp only [envTestH, @id ((fvxR A y).decode (A.C.store y.σ.core) = some x.env) hs.dec]

/-- **A pure test of the environment without arguments** at the arms' form: any signature that asks nothing of the
registers. -/
theorem envTestA_of' {T : Tables2} {β : Type} {sq : QSig T β} {a : β} {f : Env → Bool} {l : Int64}
    (hP : PinsCIR A T) (hc : (qC sq (fun x _ => some (f x.env))).Meets 0 l) (hr : ∀ x t, sq.regs x a t)
    (hxc : sq.xcells a = emp) (hxa : sq.xacc a) (hn : sq.need ≤ 256) : (envTestA A f).Meets 0 l := by
  refine check_lift hP hc (fun _ => a) (fun _ => hxc) (fun _ => hxa) rfl hn (fun _ _ _ _ _ => hr _ _) ?_
  intro y x t b hs _ hb
  rw [← Option.some.inj hb]
  exact envTest_at hs f

/-- **A pure test of the environment without arguments** at the arms' form, from the contract that asks `n` bytes of
stack and nothing else. -/
theorem envTestA_of {T : Tables2} {f : Env → Bool} {l : Int64} {n : Nat} (hP : PinsCIR A T) (hn : n ≤ 256)
    (hc : (qC (T := T) (α := Unit) { regs := fun _ _ _ => True, need := n } (fun x _ => some (f x.env))).Meets 0 l) :
    (envTestA A f).Meets 0 l :=
  envTestA_of' (a := ()) hP hc (fun _ _ => trivial) rfl trivial hn

/-- The register facts of `field0A` at the store `st`. -/
def F0Regs (st : Store) (a : F0Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = a.T ∧ st.decodeN a.T = some a.N ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 a.p ∧ a.p < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat = a.b ∧
    (match a.body with
      | .inl B => t.regs.rcx.toBitVec = 1#64 ∧ st.decodeN a.b = some B
      | .inr E => t.regs.rcx.toBitVec = 0#64 ∧ st.decodeE a.b = some E)

/-- **`field0_ok`** at the arms' form, from any contract over the concrete cells whose registers and whose model follow
from the register facts of `field0A` read at the opened view. -/
theorem field0A_of' {T : Tables2} {β : Type} {sq : QSig T β} {mq : QX T → β → Option Bool} {l : Int64}
    (hP : PinsCIR A T) (hc : (qC sq mq).Meets 0 l) (F : F0Args → β) (hxc : ∀ a, sq.xcells (F a) = emp)
    (hxa : ∀ a, sq.xacc (F a)) (hn : sq.need ≤ 256)
    (hr : ∀ (x : QX T) (a : F0Args) (t : MachineData), QRep x → F0Regs x.st a t → sq.regs x (F a) t)
    (hm : ∀ (x : QX T) (a : F0Args) (t : MachineData), QRep x → F0Regs x.st a t →
      mq x (F a) = some (byteFieldOk x.env a.N a.p a.test)) :
    (field0A A).Meets 0 l := by
  have hF : ∀ (y : AArgsR A F0Args) (x : QX T) (t : MachineData), SplitAt A y x →
      F0Regs (stOR A y.σ) y.a t → F0Regs x.st y.a t := by
    intro y x t hs h
    rw [hs.st]; exact h
  refine check_lift hP hc F hxc hxa rfl hn (fun y x t hs h => hr x y.a t hs.rep (hF y x t hs h)) ?_
  intro y x t b hs h hb
  rw [hm x y.a t hs.rep (hF y x t hs h)] at hb
  rw [← Option.some.inj hb]
  exact envTest_at hs _

/-- **`field0_ok`** at the arms' form, from the contract that asks the register facts of `field0A` and `n` bytes of
stack. -/
theorem field0A_of {T : Tables2} {l : Int64} {n : Nat} (hP : PinsCIR A T) (hn : n ≤ 256)
    (hc : (qC (T := T) (α := F0Args) { regs := fun x a t => F0Regs x.st a t, need := n }
      (fun x a => some (byteFieldOk x.env a.N a.p a.test))).Meets 0 l) : (field0A A).Meets 0 l :=
  field0A_of' hP hc id (fun _ => rfl) (fun _ => trivial) hn (fun _ _ _ _ h => h) (fun _ _ _ _ _ => rfl)

/-! ## `env_find` -/

omit [XHost] in
/-- A constant's record lies at a nonzero address. -/
theorem crec_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (h : CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨hax, -, hok⟩ | ⟨hax, -, hok⟩⟩ := h
  · have h6 : o + 6 ≤ e.et := hok.1
    have hle := hrep.et_le
    have hg := hrep.eb_geom
    intro h0
    have h1 := congrArg BitVec.toNat (hax.symm.trans h0)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    lia
  · have h6 : o + 6 ≤ e.rt := hok.1
    have hle := hrep.rt_le
    have hg := hrep.rb_geom
    intro h0
    have h1 := congrArg BitVec.toNat (hax.symm.trans h0)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    lia

/-- `env_find`'s answer as a test: nonzero exactly when the view has the name. -/
theorem find_resNZ {σ' : Type} (z : σ') {x : ConLecheX86.F2.Prove.Env.FindArgs} {t s : MachineData}
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e)
    (hr : ConLecheX86.F2.Prove.Env.envFindC.res x t s) : resNZ (x.V.findV x.st x.n).isSome z s := by
  obtain ⟨hr, -⟩ := hr
  unfold resNZ
  cases hf : x.V.findV x.st x.n with
  | none =>
    rw [hf] at hr
    exact ⟨fun hne => absurd hr.1 hne, fun hc => by simp at hc⟩
  | some c =>
    rw [hf] at hr
    exact ⟨fun _ => rfl, fun _ => crec_ne_zero hrep hr⟩

omit [XHost] in
/-- The ghost of the cells with a smaller fuel is a check's step. -/
theorem qrep_fuel {T : Tables2} {x : QX T} (h : QRep x) {f' : Nat} (hf : f' ≤ x.f) :
    CheckStep x { x with f := f' } ∧ QRep { x with f := f' } :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩,
    ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩⟩

/-- **`env_find`** at the arms' form. -/
theorem findA_of {T : Tables2} {l : Int64} (hP : PinsCIR A T)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 l) : (findA A).Meets 0 l := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hc ?_
  intro y t mm R hargs hacc hsat
  obtain ⟨h14, h15, hrg, hlo, -⟩ := hargs
  obtain ⟨⟨hA, -⟩, -⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hsat (by simp only [findA, amCR, ACellsR]; xent)
  obtain ⟨x, F, hs, hV, hS, hB, -, hqa, hck, -⟩ := split_at hP y hlo hH
  have hq := hqa hA
  refine ⟨⟨x.st, x.V, x.img, x.e, y.a, 0, x.f⟩,
    (T.cells x.S x.tv ∗ ConLecheX86.Prove.F9.PinsC.LimitCell x.S x.lim ∗ ConLecheX86.Prove.F9.PinsC.HCells x.S x.hs ∗
      ConLecheX86.Prove.F9.PinsC.WalkArea x.S x.gen x.wb x.ws ∗
      ConLecheX86.Prove.Store.LitCell x.S x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells x.S x.num) ∗ F ∗ DeclCells y.S y.d ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_,
    ⟨⟨hs.rep.img, hs.rep.env, ?_, hrg.1⟩, hs.rep.fuel⟩, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · simp only [findA, amCR, ConLecheX86.F2.Prove.Env.envFindC, ACellsR]
    rw [h14, h15, ← hS, ← hB]
    rw [← hS, ← hB] at hV
    refine entails_trans (sepConj_mono_left (sepConj_mono_right hV)) ?_
    unfold QCells
    exact Entails.of_eq (by ac_rfl)
  · show ∃ v, x.st.node? y.a = some (.n v)
    rw [hs.st]; exact hrg.2.2
  · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∧ EnvAcc x.e
    rw [h14, h15, ← hS, ← hB]
    exact ⟨hq.1, hq.2.2.1⟩
  · intro s hr
    simp only [ConLecheX86.F2.Prove.Env.envFindC]
    rw [h14, h15, ← hS, ← hB, sepExists_sepConj]
    refine sepExists_elim fun f' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hf' => ?_
    obtain ⟨hcs, hrep'⟩ := qrep_fuel hs.rep hf'
    obtain ⟨g', hent, hg, -, -⟩ := hck _ hcs hrep'
    refine entails_trans ?_ (amCR_post (A := A) (y := y) (t := t.noMem) (s := s)
      ((fvxR A y).findV (stOR A y.σ) y.a).isSome y.σ g' rfl ?_ hg)
    · unfold ACellsR
      refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (sepConj_mono_right hent))
      simp only [QCells]
      rw [hS]
      ac_rfl
    · have h1 := find_resNZ y.σ hs.rep.env hr
      rw [← hs.st, ← hs.V]
      exact h1

end

end ConLecheX86.F2.Prove.F9.Sg
