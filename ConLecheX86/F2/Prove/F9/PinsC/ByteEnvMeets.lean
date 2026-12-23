import ConLecheX86Text.Version14
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.F2.Prove.Env.NameTestText
import ConLecheX86.F2.Prove.Env.TestModelSlots
import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvIface
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env.Tests

namespace ConLecheX86.F2.Prove.F9.PinsC

/-- The ghost of a test at a check's cells. -/
def exQ {T : Tables2} (x : QX T) : EX := ⟨x.st, x.img, x.V, x.e, x.hs, x.f, x.lim, x.lo⟩

/-- The cells of a check at a call of a test, reassociated. -/
theorem ac_check (A Tb E F LM H W X M : SepProp) :
    (A ∗ Tb ∗ E ∗ F ∗ LM ∗ H ∗ W) ∗ X ∗ M = ((A ∗ E ∗ F ∗ LM ∗ H) ∗ M) ∗ (Tb ∗ W ∗ X) := by
  simp only [sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- **A check's cells are a test's cells beside the frame.** -/
theorem cells_check {T : Tables2} (x : QX T) (S B : BitVec 64) (hS : S = x.S) (hB : B = x.B) (f : Nat) (X Mem : SepProp) :
    QCells (x.upd (f, x.gen, x.ws)) ∗ X ∗ Mem =
      (ECells B S (exQ x) f ∗ Mem) ∗ (T.cells x.S x.tv ∗
        (ConLecheX86.Prove.F9.PinsC.WalkArea x.S x.gen x.wb x.ws ∗
          ConLecheX86.Prove.Store.LitCell x.S x.lr) ∗ X) := by
  rw [hS, hB]
  exact ac_check _ _ _ _ _ _ _ _ _

variable [XHost]

/-- **A test's contract gives the check form**, where the check's registers imply the test's (`hregs`) and the check's
answer is the test's (`hF`), at every state whose images stand for the store and the view. -/
theorem qC_of_eC {T : Tables2} {α β : Type} {sig : ESig β} {m : EX → β → Bool} {qs : QSig T α}
    {F : QX T → α → Option Bool} {entry : Int64} (g : QX T → α → β) (h : (eC sig m).Meets 0 entry)
    (hregs : ∀ x a t, QRep x → qs.regs x a t → sig.regs (exQ x) (g x a) t)
    (hneed : sig.need ≤ qs.need)
    (hF : ∀ x a t, QRep x → qs.regs x a t → F x a = some (m (exQ x) (g x a))) :
    (qC qs F).Meets 0 entry := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, hrg, hrep, hroom⟩ := hargs
  obtain ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩ := hacc
  have hlen : y.x.hs.length = 4096 := hrep.pins.1
  refine ⟨(⟨exQ y.x, g y.x y.a⟩ : EArgs β), T.cells y.x.S y.x.tv ∗
    (ConLecheX86.Prove.F9.PinsC.WalkArea y.x.S y.x.gen y.x.wb y.x.ws ∗
      ConLecheX86.Prove.Store.LitCell y.x.S y.x.lr) ∗ qs.xcells y.a, ?_, ?_, ?_, ?_, ?_,
    fun _ _ he => he⟩
  · exact Entails.of_eq (cells_check y.x _ _ h14 h15 y.x.f _ _)
  · exact ⟨hregs y.x y.a _ hrep hrg, ⟨hrep.img, hrep.env, hlen, hrep.fuel, hrep.slack⟩,
      Nat.le_trans (Nat.add_le_add_left hneed _) hroom⟩
  · show EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec (exQ y.x) ∧ _
    rw [h14, h15]
    exact ⟨⟨hsa, hea, by simpa [hlen] using hha⟩, harea⟩
  · intro s hres
    show (∃∗ f' : Nat, _) ∗ _ ⊢ _
    rw [sepExists_sepConj]
    refine Entails.sepExists_elim fun f' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hf' => ?_
    have hf : f' ≤ y.x.f := hf'
    refine Entails.sepExists_right (y.x.upd (f', y.x.gen, y.x.ws)) ?_
    refine entails_trans ?_ (pure_intro ⟨CheckStep.upd hf, hrep.fuel_down hf⟩)
    exact Entails.of_eq (cells_check y.x _ _ h14 h15 f' _ _).symm
  · intro s hres
    exact ⟨_, hF y.x y.a _ hrep hrg, hres⟩

/-! ## The slots' names as nodes -/

omit [XHost] in
theorem slot_node {T : Tables2} {x : QX T} (hrep : QRep x) (k : WkN) :
    ∃ v, x.st.node? (x.hs.getD k.idx 0#32).toNat = some (.n v) :=
  ConLecheX86.F2.Prove.Env.Tests.node_of_decodeN (slot_wk hrep.pins k)

/-! ## What the view finds is of the store -/

omit [XHost] in
/-- A name node of a well-formed store decodes. -/
theorem name_of_node {st : Store} (hwf : st.WF) {h : Handle} (hn : ∃ v, st.node? h = some (.n v)) :
    ∃ N, st.decodeN h = some N := by
  obtain ⟨v, hv⟩ := hn
  exact Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeN_isSome_of_view hwf (ConLecheX86.Link.viewN_of_node hv))

omit [XHost] in
/-- Every constant that the view finds decodes. -/
theorem foundDec_of_rep {T : Tables2} {x : QX T} (hrep : QRep x) : FoundDec x.st x.V := by
  intro n c hc
  obtain ⟨C, hC⟩ := ConLecheX86.Link.ProjH.findV_decCI hrep.okv hc
  exact ⟨_, ConLecheX86.Link.ProjH.decCI_cv hC⟩

omit [XHost] in
/-- A handle that decodes to a term is an expression node. -/
theorem viewE_of_decodeE {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : (st.viewE? h).isSome := by
  cases hv : st.viewE? h with
  | some _ => rfl
  | none =>
    rw [Store.decodeE, hv] at hd
    cases hd

omit [XHost] in
/-- The type of every constant that the view finds is an expression node. -/
theorem typeOK_of_rep {T : Tables2} {x : QX T} (hrep : QRep x) (h : Handle) : TypeOK x.st x.V h := by
  intro c hc
  obtain ⟨v, hv⟩ := foundDec_of_rep hrep h c hc
  exact viewE_of_decodeE (ConLecheX86.Link.ProjH.decCV_inv hv).2.2

omit [XHost] in
/-- The body of the first field's entry in every projection table is an expression node. -/
theorem bodyOK_of_rep {T : Tables2} {x : QX T} (hrep : QRep x) {h : Handle} (hn : ∃ v, x.st.node? h = some (.n v)) :
    BodyOK x.st x.V h := by
  intro e he
  obtain ⟨N, hN⟩ := name_of_node hrep.img.wf hn
  rcases findProj_dec hrep.img.wf hrep.okv hN 0 with ⟨h0, -⟩ | ⟨e', E, he', -, -, -, -, -, hb⟩
  · rw [h0] at he; cases he
  · obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
    exact viewE_of_decodeE (hb (bodiesOK_of_rep hrep.env h))

/-! ## The instances -/

variable (T : Tables2) {entry : Int64}

/-- **`nat_lit_ok` answers `natLitSupported`.** -/
theorem natLitC_of_eC (h : natLitEC.Meets 0 entry) : (natLitC T).Meets 0 entry := by
  refine qC_of_eC (fun _ _ => ()) h ?_ (show 48 ≤ 512 by decide) ?_
  · intro x a t hrep _ i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact slot_node hrep .natName
    · exact slot_node hrep .natZeroName
    · exact slot_node hrep .natSuccName
  · intro x a t hrep _
    exact congrArg some (natLit_slots hrep.img.wf hrep.okv hrep.pins).symm

/-- The low half of a register, in the two ways the contracts write it. -/
theorem low_half {r : BitVec 64} {a : Nat} (h : (r.setWidth 32).toNat = a) : r.toNat % 2 ^ 32 = a := by
  rw [← h, BitVec.toNat_setWidth]

/-- **`lit_name_ok` answers `litShapeOk` of the constant stored at the name.** -/
theorem litNameC_of_eC (h : ConLecheX86.F2.Prove.Env.Tests.litNameC.Meets 0 entry) :
    (litNameC T).Meets 0 entry := by
  refine qC_of_eC (fun _ a => a) h ?_ (show 32 ≤ 512 by decide) ?_
  · intro x a t hrep hr
    exact ⟨low_half hr.1, hr.2, hrep.pins, foundDec_of_rep hrep⟩
  · intro x a t hrep hr
    obtain ⟨N, hN⟩ := name_of_node hrep.img.wf hr.2
    show (x.st.decodeN a).map _ = some ((nameOkM x.st x.V a).getD false)
    rw [hN, nameOkM_eq hrep.okv hN]
    rfl

/-- **`byte_arr_ok` answers `byteArraySupported`.** -/
theorem byteArrC_of_eC (h : ConLecheX86.F2.Prove.Env.Tests.byteArrC.Meets 0 entry) :
    (byteArrC T).Meets 0 entry := by
  refine qC_of_eC (fun _ _ => ()) h ?_ (show 64 ≤ 512 by decide) ?_
  · intro x a t hrep _
    refine ⟨?_, hrep.pins, foundDec_of_rep hrep⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slot_node hrep .natName
    · exact slot_node hrep .natZeroName
    · exact slot_node hrep .natSuccName
    · exact slot_node hrep .byteArrayName
    · exact slot_node hrep .byteArrayMkName
    · exact slot_node hrep .arrayName
    · exact slot_node hrep .arrayMkName
    · exact slot_node hrep .uint8Name
    · exact slot_node hrep .listName
    · exact slot_node hrep .listNilName
    · exact slot_node hrep .listConsName
  · intro x a t hrep _
    show some (byteArraySupported x.env) = some ((byteArrM x.st x.V x.hs).getD false)
    rw [byteArr_slots hrep.img.wf hrep.okv hrep.pins]
    rfl

/-- **`byte_tower_ok` answers `byteTowerOk`.** -/
theorem byteTowerC_of_eC (h : byteTowerEC.Meets 0 entry) : (byteTowerC T).Meets 0 entry := by
  refine qC_of_eC (fun _ _ => ()) h ?_ (show 32 ≤ 512 by decide) ?_
  · intro x a t hrep _
    have h8 := slot_node hrep .uint8Name
    have hv := slot_node hrep .bitVecName
    have hf := slot_node hrep .finName
    exact ⟨⟨h8, typeOK_of_rep hrep _, bodyOK_of_rep hrep h8⟩, ⟨hv, typeOK_of_rep hrep _, bodyOK_of_rep hrep hv⟩,
      ⟨hf, typeOK_of_rep hrep _, bodyOK_of_rep hrep hf⟩⟩
  · intro x a t hrep _
    exact congrArg some
      (byteTower_slots hrep.img.wf hrep.okv (bodiesOK_of_rep hrep.env) hrep.pins).symm

/-! ## At the pinned text -/

open ConLecheX86.Text.Version14

variable {k ks kp kl ke ki kz : Nat}

theorem nat_lit_ok_check (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok") :=
  natLitC_of_eC T (nat_lit_ok_meets hk hs hef)

theorem lit_name_ok_check (hk : XInfixAt fn.byte_env k) (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok") :=
  litNameC_of_eC T (lit_name_ok_meets hk hl hef hE)

theorem byte_arr_ok_check (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok") :=
  byteArrC_of_eC T (byte_arr_ok_meets hk hs hl hef hE)

theorem byte_tower_ok_check (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp)
    (he : XInfixAt fn.env_find ke) (hi : XInfixAt fn.ib_strip_pis ki) (hz : XInfixAt fn.lvl_zeroness kz) :
    (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok") :=
  byteTowerC_of_eC T (byte_tower_ok_meets hk hp he hi hz)

end ConLecheX86.F2.Prove.F9.PinsC
