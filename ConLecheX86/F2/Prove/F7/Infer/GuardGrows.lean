import ConLecheX86.F2.Prove.F7.Infer.GuardCuts
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Guard.Grows
open_if_ns ConLecheX86.Prove.F7.Infer.Guard.Grows ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

/-! ## Unfolding lemmas (by `rfl`): this module makes no equation lemma of another module's definition -/

section Unfold

theorem kcells_def [XHost] (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (StoreCells2 B S x.img ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept) := rfl

theorem knotWords_def (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = (LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗ TowerCell S e) := rfl

theorem limitCell_def (S lim : BitVec 64) : LimitCell S lim = ((S + 56#64) ↦₆₄ lim) := rfl

theorem fuelCell_def (S : BitVec 64) (φ : Nat) :
    ConLecheX86.Prove.F7.FuelCell S φ = ((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) := rfl

theorem envFuelCell_def (S : BitVec 64) (f : Nat) :
    ConLecheX86.Prove.Env.FuelCell S f = ((S + 64#64) ↦₆₄ BitVec.ofNat 64 f) := rfl

theorem towerCell_def (S : BitVec 64) (e : Bool) :
    TowerCell S e = ((S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat) := rfl

theorem ilCells_def (x : GuardSig.IL) : GuardSig.IL.cells x =
    X86WP.Heap.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (x.vs.reverse.map (BitVec.ofNat 32)) :=
  rfl

theorem envFindC_pre [XHost] (x : ConLecheX86.F2.Prove.Env.FindArgs) (t : MachineData) : ConLecheX86.F2.Prove.Env.envFindC.pre x t =
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
      ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec x.f) := rfl

theorem envFindC_post [XHost] (x : ConLecheX86.F2.Prove.Env.FindArgs) (t r : MachineData) : ConLecheX86.F2.Prove.Env.envFindC.post x t r =
    (∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      EnvCells t.regs.r14.toBitVec x.e ∗ ConLecheX86.Prove.Env.FuelCell t.regs.r14.toBitVec f')) := rfl

end Unfold

section EnvFind
variable (W : KView) [XHost]

/-- What `env_find` answers for the name `nm` in the image `e`: the CREC of `findV st fe nm` (`rax`) with its list
base (`rdx`), or both 0. -/
def FindAnsGr (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some c => CRecAt e c s.regs.rax.toBitVec s.regs.rdx.toBitVec

omit [XHost] in
theorem rsp_sub8_toNatGr (r : BitVec 64) (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- **`env_find` called from a function in the knot form**. -/
theorem wpS_callEnvFindGr {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 f)
    (y : KArgs (KView.withEnv W) β) (x : KImg (KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (KView.withEnv W) y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : KAcc (KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → FindAnsGr y.fe σ.store x.env nm (afterCall s s') →
      (afterCall s s').regs.rdi = s.regs.rdi → (afterCall s s').regs.r9 = s.regs.r9 →
      (afterCall s s').regs.r10 = s.regs.r10 → (afterCall s s').regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (KView.withEnv W) y x φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNatGr s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let fa : ConLecheX86.F2.Prove.Env.FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (KView.withEnv W).T.cells y.S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
      (KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (ConLecheX86.F2.Prove.Env.envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindC_pre, e14, e15, e14', e15', fa, KAt, kcells_def, knotWords_def, fuelCell_def,
      envFuelCell_def, KView.withEnv_envCells]
    rw [hsplit, show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [envFindC_post, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, hdi, h9, h10, h11⟩ := hres
    have hdi' : (afterCall s s').regs.rdi = s.regs.rdi := by
      rw [show (afterCall s s').regs.rdi = (afterCall s s').noMem.regs.rdi from rfl, hdi]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h9' : (afterCall s s').regs.r9 = s.regs.r9 := by
      rw [show (afterCall s s').regs.r9 = (afterCall s s').noMem.regs.r9 from rfl, h9]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h10' : (afterCall s s').regs.r10 = s.regs.r10 := by
      rw [show (afterCall s s').regs.r10 = (afterCall s s').noMem.regs.r10 from rfl, h10]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h11' : (afterCall s s').regs.r11 = s.regs.r11 := by
      rw [show (afterCall s s').regs.r11 = (afterCall s s').noMem.regs.r11 from rfl, h11]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    refine hret s' φ' hφ' hans hdi' h9' h10' h11' mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14, e15, e14', e15', KAt, kcells_def, knotWords_def, fuelCell_def, envFuelCell_def,
      KView.withEnv_envCells, Reg64s.get64]
    rw [hsplit, show (KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end EnvFind

theorem viewE_of_nodeGr {st : Store} {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  delta Store.viewE?; rw [hv]

theorem live_factsGr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧ 2 ≤ h ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 :=
  ConLecheX86.Prove.Store.live_facts2 hok hv

/-- Every expression node takes at least 3 units (12 bytes for app/lam/pi, twice its words, at least 4, else). -/
theorem units3Gr (v : NodeE) : 3 ≤ (Node.e v).units := by
  unfold Node.units; split
  · lia
  · have := two_le_words (Node.e v); lia

theorem ls_factsGr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    FieldsOK2 img.us h (.ls us) ∧ 2 ≤ h ∧ h + 4 + us.length ≤ img.top ∧ img.top ≤ img.us.length ∧
      img.top ≤ 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  have h6 := hok.top
  rw [hev] at hF h1
  refine ⟨hF, h1.1, ?_, ?_, ?_⟩
  · have h7 : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
    rw [h7] at h1; simp only [Handle] at h1 ⊢; lia
  · lia
  · lia

/-- Every level of a live level list decodes. -/
theorem ls_decodesG {st : Store} (hwf : st.WF) {h : Handle} {hs : List Handle} (hv : st.viewLs? h = some hs) :
    ∀ v ∈ hs, (st.decodeL v).isSome := by
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeLs_isSome_of_view hwf hv)
  obtain ⟨hs', hv', -, hd⟩ := ConLecheX86.Link.decodeLs_inv hus
  rw [hv] at hv'
  cases hv'
  have h0 := ConLecheX86.Link.decodeLList_isSome st hs
  rw [hd] at h0
  exact fun v hv => List.all_eq_true.mp h0.symm v hv

/-- `lsView` of a live level list. -/
theorem lsView_runGr {h : Handle} {s : RState} {a : List Handle} (hv : s.store.viewLs? h = some a) :
    Red.lsView h s = .ok (a, s) := by
  delta Red.lsView Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hv, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

/-- `cmpq a, b; cmova a, b`: the smaller of the two. -/
theorem cmova_minG {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    (if a.ult b = true then a else b).toNat = min x y := by
  split
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    lia
  · rename_i h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    lia

/-- The caller's cells of `inst_lparams` with both lists in the image: none. -/
theorem ila_xcellsG (b : BitVec 64) (q u : Nat) (ks vs : List Handle) (h : Handle) :
    ILA.xcells ⟨.env b q, .arena u, ks, vs, h⟩ = (emp ∗ emp) := rfl

/-- `y &&& -16` is `y` rounded down to 16. -/
theorem and_m16G (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_valGr {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hn, he⟩ := node?_eq_some hn
  have ht := har.tag_byte hn
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> exact of_decide_eq_true rfl
  have ht' : (us.getD h 0#32).toNat % 256 = tagOf (.e e) := ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem tag_ofGr {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_valGr har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> exact of_decide_eq_true rfl
  lia

/-- A handle that decodes as an expression is live. -/
theorem live_of_decodeGr {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  show (st.viewE? h).isSome
  rw [viewE_of_nodeGr hv]; rfl

/-- The children of a live `forallE` node are below it and live. -/
theorem forall_kidsGr {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decodeGr (by rw [ht]; rfl), live_of_decodeGr (by rw [hb]; rfl)⟩

/-- An end's memory: the callee's or the function's cells absorbed. -/
theorem end_anyGr {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A u32 load zero-extended: the low half of the word. -/
theorem sw_lowGr (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  show _ = w.toNat / 2 ^ 0 % 2 ^ 32
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  lia

theorem natLTGr {a b : Nat} (h : a < b) : a < b := h

theorem msplitGr (a : BitVec 64) (n i j : Nat) (hn : n = i + j) (c : BitVec 64) (hc : a + BitVec.ofNat 64 i = c)
    (h : i + j ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion c j := by
  rw [hn, memRegion_split a i j h, hc]

/-- `gZ` is a multiple of 16, at least 80 and below `2^38` for 32-bit counts. -/
theorem gZ_facts {nP i : Nat} (hn : nP < 2 ^ 32) (hi : i < 2 ^ 32) :
    gZ nP i % 16 = 0 ∧ 80 + 16 * i + 4 * nP ≤ gZ nP i ∧ gZ nP i < 2 ^ 38 := by
  delta gZ; lia

/-! ## The parameter loop `infer_guard__gopen`: its own cut table -/

section Loop
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The buffer's base for `nP` parameters and the field index `i` (`GOpen.bp`). -/
def obp (t : MachineData) (nP i : Nat) : BitVec 64 := t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ nP i)

/-- The free variables' array (`GOpen.ac`). -/
def oac (t : MachineData) (nP i : Nat) : BitVec 64 := obp t nP i + BitVec.ofNat 64 (80 + 16 * i)

/-- The loop's cut: `c` parameters opened (`acc`, innermost first), the residual `e`, the state, image, fuel. -/
inductive OCutGr where
  | op (c : Nat) (acc : List H) (e : H) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat)

/-- The registers and facts at `infer_guard__gopen`. -/
def OPreGr (n : Nat) (y : KArgs (KView.withEnv W) GArg) (t : MachineData) (nP g : Nat) (gs : Level) (c : Nat)
    (acc : List H) (e : H) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = obp t nP y.a.i ∧ s.regs.rbp.toBitVec = obp t nP y.a.i ∧
    s.regs.r13.toBitVec = oac t nP y.a.i ∧ s.regs.rbx.toBitVec.toNat = e ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (obp t nP y.a.i).toNat ∧
    (obp t nP y.a.i).toNat + gZ nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
    y.a.i < 2 ^ 32 ∧ nP = y.a.tb.numParams ∧ nP < 2 ^ 32 ∧ c ≤ nP ∧ acc.length = c ∧
    y.a.D < 2 ^ 29 ∧
    RunsTo (checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ) y.σ.store.ctx
      (openPisHF2 (afterOpen (K y.fe n y.e) gs y.a.D nP y.a.i) acc (nP - c) e (y.a.D + c)) σ ∧
    LiveE σ.store e ∧ (∀ v ∈ acc, LiveE σ.store v) ∧ g < 2 ^ 32 ∧
    σ.store.decodeL g = some gs ∧ Level.zeronessOf gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe x σ ∧ KGeom (KView.withEnv W) y.x x ∧ Grown y.σ.store σ ∧
    φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- The memory at `infer_guard__gopen`: `OpenedMem` with the counter `c` and `c` free variables stored. -/
def OMem (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (nP g c : Nat)
    (acc : List H) (x : KImg (KView.withEnv W)) (φ : Nat) : SepProp :=
  Body.BFrame ra t ∗
    (((obp t nP y.a.i ↦₆₄ BitVec.ofNat 64 (gZ nP y.a.i)) ∗ ((obp t nP y.a.i + 8#64) ↦₆₄ BitVec.ofNat 64 c) ∗
        ((obp t nP y.a.i + 16#64) ↦₆₄ 0#64) ∗ ((obp t nP y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((obp t nP y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 nP) ∗ ((obp t nP y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 g) ∗
        ((obp t nP y.a.i + 48#64) ↦₆₄ BitVec.ofNat 64 y.a.D) ∗ memRegion (obp t nP y.a.i + 56#64) (24 + 16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 (oac t nP y.a.i) (acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (oac t nP y.a.i + BitVec.ofNat 64 (4 * c)) ((4 * nP + 15) / 16 * 16 - 4 * c)) ∗
      ((KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((obp t nP y.a.i).toNat - y.lo.toNat)) ∗ R))

/-- The loop's cut table (one cut). -/
def openCuts (n : Nat) (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData)
    (nP g : Nat) (gs : Level) : Cuts (OCutGr W) where
  lab | .op .. => "infer_guard__gopen"
  pre | .op c acc e σ x φ => fun s => OPreGr W K n y t nP g gs c acc e σ x φ s
  mem | .op c acc _ _ x φ => fun _ => SepProp.Satisfies (OMem W y R ra t nP g c acc x φ)
  meas | .op c .. => fun _ => nP - c

set_option maxHeartbeats 4000000 in
theorem r_open {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) (hopen : OpenedGoal W K n y R ra t)
    {ni nf : Nat} (hni : ni + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack)
    (hil : (GuardSig.instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (nP g : Nat) (gs : Level) (i : OCutGr W) :
    (openCuts W K n y R ra t nP g gs).Region ((guardC2 W K n).Outcome 0 y R ra t) i := by
  rcases i with ⟨c, acc, e, σ, x, φ⟩
  xenter hk
  obtain ⟨hsp, hbp, h13, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hnw, hφn, hφt, hi32,
    hnP, hnP32, hc, hlen, hD29, hM, hle, hacc, hg32, hgs, hzn, hrep, hgeo, hext, hφ, hext_pk, hka⟩ := hpre
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hle
  obtain ⟨htag, hfl, he1, helen, he32⟩ := live_factsGr hok hv
  have hu3 : 3 ≤ (Node.e v).units := units3Gr v
  obtain ⟨hz16, hzge, hzlt⟩ := gZ_facts hnP32 hi32
  have hrl := t.regs.rsp.toBitVec.isLt
  have hcs : cStackSlack = 331776 := rfl
  have hbN : s.regs.rbp.toBitVec.toNat + gZ nP y.a.i + 88 = t.regs.rsp.toBitVec.toNat := by rw [hbp]; exact hnw
  obtain ⟨hsr, hsw⟩ : StackAt (88 + gZ nP y.a.i) t.regs.rsp.toBitVec := harea.guard (by lia)
  have ebp : t.regs.rsp.toBitVec - BitVec.ofNat 64 (88 + gZ nP y.a.i) = s.regs.rbp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [ebp] at hsr hsw
  have e13 : s.regs.r13.toBitVec = s.regs.rbp.toBitVec + BitVec.ofNat 64 (80 + 16 * y.a.i) := by
    rw [h13, hbp]; rfl
  have h13w : WrOK s.regs.r13.toBitVec ((4 * nP + 15) / 16 * 16) := by
    refine hsw.within ?_
    rw [e13, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    delta gZ at hzge ⊢
    lia
  have hSs : y.S = s.regs.r14.toBitVec := by rw [← hS, h14]
  have hBs : y.B = s.regs.r15.toBitVec := by rw [← hB, h15]
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBs ▸ (hka.of_geom hgeo).1.2.1
  simp only [OMem, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
  simp only [hSs, hBs]
  rw [← hbp, ← h13]
  have hspbp : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := hsp.trans hbp.symm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBr (fun hUg => ?_)
  obtain ⟨re0, ae0⟩ := hUg.tag s.regs.rbx.toBitVec (by lia)
  obtain ⟨re1, ae1⟩ := hUg.unit s.regs.rbx.toBitVec 4 1 rfl (by lia)
  xrun hk stops ["infer_guard__gopened"]
  case ht =>
    rename_i hge
    have hcn : c = nP := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      lia
    refine exit_runs (fun m hm => runs_trans (hopen ⟨nP, acc, e, g, gs, σ, x, φ⟩ _ ?_ m ?_)
      (fun st hst => Runs.done (Or.inl hst)))
    · refine ⟨hsp, hbp, h13, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hD29, hnP,
        hnP32, by rw [hlen, hcn], ?_, hle, hacc, hg32, hgs, hzn, hrep, hgeo, hext, hφ, hext_pk, hka⟩
      have hM' := hM
      rw [hcn, Nat.sub_self] at hM'
      exact hM'
    · refine SepProp.Satisfies.mono ?_ hm
      have eo : t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ nP y.a.i) = s.regs.rbp.toBitVec := by
        rw [hbp]; rfl
      delta OpenedMem GOpen.bp GOpen.ac
      dsimp only
      rw [eo, ← e13, ← hcn]
      simp only [kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
      simp only [hSs, hBs]
      xent
  case ht =>
    xend
    rw [guardC2_outcome]
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (end_anyGr hm (by xent))
  rename_i hlt h7 _
  rw [hbx] at h7
  have hte := tag_ofGr hok.arena hv (by decide) h7
  obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
    cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd hte (of_decide_eq_true rfl)
  have hpk1 : x.img.us.getD (e + 1) 0 = BitVec.ofNat 32 dom := hfl.1
  obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kidsGr hok.wf hv
  have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw he32
  have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw he32
  have hcl : c < nP := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
    lia
  have h13N : s.regs.r13.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + (80 + 16 * y.a.i) := by
    rw [e13, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have htopN : (s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64).toNat = s.regs.r13.toBitVec.toNat + 4 * c := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have htop : s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64 - BitVec.ofNat 64 (4 * acc.length) =
      s.regs.r13.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, htopN, BitVec.toNat_ofNat, hlen]
    lia
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (88 + gZ nP y.a.i + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hspbp, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hrsp8]; exact harea.below (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hspbp]; lia
  have hlimb : y.lim.toNat ≤ s.regs.rbp.toBitVec.toNat := hbp ▸ hlim
  xcallK2 hil with ({ y with x := x, σ := σ, φ := φ, a :=
      ⟨dom, s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64, acc, 0⟩ } : KArgs (KView.withEnv W) GuardSig.IL)
    (frame := F1)
  case hmem =>
    simp only [KAt, ilCells_def, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    rw [htop, hspbp]
    simp only [hSs, hBs]
    xent
  case h14 => exact hSs.symm
  case h15 => exact hBs.symm
  case hregs =>
    refine ⟨?_, rfl, ?_, rfl, hld, hacc, ?_⟩
    · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom
      rw [hbx]; exact unit_val hpk1 hd32
    · show (BitVec.ofNat 64 c).toNat = acc.length
      rw [BitVec.toNat_ofNat, hlen]; lia
    · show 4 * acc.length ≤ (s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64).toNat
      rw [htopN, hlen]; lia
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspbp]; lia
  case hacc => exact hka.of_geom hgeo
  case hxacc =>
    show RdOK (s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64 - BitVec.ofNat 64 (4 * acc.length)) (4 * acc.length)
    rw [htop]
    exact RdOK.within_wr h13w (by rw [BitVec.sub_self, hlen]; simp only [BitVec.toNat_zero]; lia)
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [guardC2_outcome]
    exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyGr hm' (by xent))
  case hret =>
  intro s1 tv σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  replace hm1 : instListHF2 dom acc 0 σ = .ok (tv, σ1) := hm1
  obtain ⟨hax1, hlt1⟩ := hres1
  replace hax1 : s1.regs.rax.toBitVec.toNat = tv := hax1
  replace hrep1 : KRep (KView.withEnv W) y.fe x1 σ1 := hrep1
  replace hgeo1 : KGeom (KView.withEnv W) x x1 := hgeo1
  replace hext1 : σ.store.Ext σ1.store := hext1
  replace hφ1 : φ1 ≤ φ := hφ1
  simp only [KAt, ilCells_def, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
  rw [htop, hspbp]
  simp only [hSs, hBs]
  have hlt32 := natLTGr (hlt1.lt32 hrep1.1.wf)
  xrun hk stops ["infer_guard__gopened"]
  refine wpS_callKF (KView.withEnv W) (F := ?F2) (by xtgt) hco
    ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨y.a.D + c, tv, true⟩ : OA) } : KArgs (KView.withEnv W) OA)
    ?hmem ?h14 ?h15 ?hregs trivial (AfterOne.first _ _) ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    rw [hspbp]
    simp only [hSs, hBs]
    xent
  case h14 => exact hSs.symm
  case h15 => exact hBs.symm
  case hregs =>
    refine ⟨?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, hlt1⟩
    · show (_ + _ : BitVec 64).toNat = y.a.D + c
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = tv
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax1]
      lia
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
  case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hspbp]; lia
  case hacc => exact hka.of_geom (hgeo.trans hgeo1)
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [guardC2_outcome]
    exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyGr hm' (by xent))
  case hret =>
  intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  replace hm2 : openC opF2 (y.a.D + c) tv true σ1 = .ok (fv, σ2) := hm2
  obtain ⟨hax2, hlf2⟩ := hres2
  replace hax2 : s2.regs.rax.toBitVec.toNat = fv := hax2
  replace hrep2 : KRep (KView.withEnv W) y.fe x2 σ2 := hrep2
  replace hgeo2 : KGeom (KView.withEnv W) x1 x2 := hgeo2
  replace hext2 : σ1.store.Ext σ2.store := hext2
  replace hφ2 : φ2 ≤ φ1 := hφ2
  have hlf32 := natLTGr (hlf2.lt32 hrep2.1.wf)
  have hext12 : σ.store.Ext σ2.store := hext1.trans hext2
  have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
  have hv2 : σ2.store.viewE? e = some (.forallE dom body) := hext12.viewE? hv
  obtain ⟨-, hfl2, -, helen2, -⟩ := live_factsGr hrep2.1 hv2
  have hpk2 : x2.img.us.getD (e + 2) 0 = BitVec.ofNat 32 body := hfl2.2
  have hgeo2' : KGeom (KView.withEnv W) y.x x2 := hgeo.trans (hgeo1.trans hgeo2)
  have hM2 : RunsTo (checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ) y.σ.store.ctx
      (openPisHF2 (afterOpen (K y.fe n y.e) gs y.a.D nP y.a.i) (fv :: acc) (nP - (c + 1)) body (y.a.D + (c + 1)))
      (putCtx σ2 (ctxAt (y.a.D + c) fv σ1.store.ctx)) := by
    have h0 := hM
    rw [show nP - c = (nP - (c + 1)) + 1 by lia] at h0
    exact ((h0.same (openPis_pi hv)).bind hm1 hext1).opened openOK_opF2 (hCF.strict hrep1) hrep1.1.wf2 hlt1 hm2
  have hBr2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := hBs ▸ (hka.of_geom hgeo2').1.2.1
  have e4c : s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * c) = s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    lia
  have hsplit4 : memRegion (s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * c)) ((4 * nP + 15) / 16 * 16 - 4 * c) =
      memRegion (s.regs.r13.toBitVec + BitVec.ofNat 64 c * 4#64) 4 ∗
        memRegion (s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * (c + 1))) ((4 * nP + 15) / 16 * 16 - 4 * (c + 1)) := by
    rw [msplitGr _ _ 4 ((4 * nP + 15) / 16 * 16 - 4 * (c + 1)) (by lia)
      (s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * (c + 1))) ?_ (by lia), e4c]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
  simp only [KAt, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
  rw [hspbp, hsplit4]
  simp only [hSs, hBs]
  xstep 2
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBr2 (fun hUg => ?_)
  obtain ⟨re2, ae2⟩ := hUg.unit s.regs.rbx.toBitVec 8 2 rfl (by lia)
  xrun hk stops ["infer_guard__gopened"]
  xcut (.op (c + 1) (fv :: acc) body (putCtx σ2 (ctxAt (y.a.D + c) fv σ1.store.ctx)) x2 φ2)
  · refine ⟨hsp, hbp, h13, ?_, h12, ?_, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hnw, hφn, hφt, hi32,
      hnP, hnP32, hcl, by rw [List.length_cons, hlen], hD29, hM2, live_put (hlb.ext hext12) _, ?_, hg32,
      (decodeL_put g _).trans (ConLecheX86.Link.decodeL_ext hext12 hgs), hzn, hCF.rep _ hrep2, hgeo2', (hext.step hext12).put _,
      Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), pads_step (σ₁ := σ2) hext hext12 hext_pk hext12_pk, hka⟩
    · show (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body
      rw [hbx]; exact unit_val hpk2 hb32
    · first | rfl | exact hdf
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact live_put hlf2 _
      · exact live_put ((hacc w hw).ext hext12) _
  · have hv32 : BitVec.ofNat 32 fv = BitVec.setWidth 32 s2.regs.rax.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hax2, BitVec.toNat_ofNat]
    have hc1 : BitVec.ofNat 64 (c + 1) = BitVec.ofNat 64 c + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    show SepProp.Satisfies (OMem W y R ra t nP g (c + 1) (fv :: acc) x2 φ2) _
    simp only [OMem, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    rw [← hbp, ← h13, List.reverse_cons, List.map_append, X86WP.Heap.WordList.words32_append, List.length_map,
      List.length_reverse, hlen, List.map_cons, List.map_nil, X86WP.Heap.pointsToWords32_cons,
      X86WP.Heap.pointsToWords32_nil, sepConj_emp, e4c, hv32, hc1]
    simp only [hSs, hBs]
    xsep hm
  · show nP - (c + 1) < nP - c
    lia

/-- **The loop runs to the function's outcome** from `infer_guard__gopen` (the fixpoint of `openCuts`). -/
theorem open_runs {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) (hopen : OpenedGoal W K n y R ra t)
    {ni nf : Nat} (hni : ni + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack)
    (hil : (GuardSig.instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (nP g : Nat) (gs : Level) (c : Nat) (acc : List H) (e : H) (σ : RState) (x : KImg (KView.withEnv W))
    (φ : Nat) {s : MachineData} (hpre : OPreGr W K n y t nP g gs c acc e σ x φ s)
    (hmem : s.dmem ⊨ OMem W y R ra t nP g c acc x φ) :
    Runs (Kraken.Labels.label! "infer_guard__gopen") s ((guardC2 W K n).Outcome 0 y R ra t) :=
  (openCuts W K n y R ra t nP g gs).runs_label
    (fun i => r_open W K hk n y R ra t hopen hni hnf hil hCF hco nP g gs i) (.op c acc e σ x φ) rfl hpre hmem

end Loop

/-! ## The environment areas apart, and the CREC `env_find` found -/

section EnvAreas
variable [XHost]

omit [XHost] in
/-- Two read-write bytes at one address do not separate. -/
theorem byte_clash {a : BitVec 64} {v w : BitVec 8} : ∀ h, ¬ ((a ↦₈ v) ∗ (a ↦₈ w)).holds h := by
  rintro h ⟨h1, h2, hd, -, e1, e2⟩
  have e1' : h1 = Heap.singleton a v := e1
  have e2' : h2 = Heap.singleton a w := e2
  subst e1' e2'
  have hc : Heap.CellDisjoint (if a = a then some (HeapCell.rw v) else none)
      (if a = a then some (HeapCell.rw w) else none) := hd.1 a
  rw [if_pos rfl, if_pos rfl] at hc
  rcases hc with h0 | h0 | ⟨b, h0, -⟩ <;> cases h0

omit [XHost] in
theorem sep_left_false {P Q : SepProp} (hP : ∀ h, ¬ P.holds h) : ∀ h, ¬ (P ∗ Q).holds h := by
  rintro h ⟨h1, h2, -, -, hp, -⟩; exact hP h1 hp

omit [XHost] in
theorem sat_false {m : DataMem} {P Q : SepProp} (hm : m ⊨ P) (he : P ⊢ Q) (hQ : ∀ h, ¬ Q.holds h) : False := by
  obtain ⟨h, hp, -⟩ := hm; exact hQ h (he h hp)

omit [XHost] in
theorem env_ne {m : DataMem} {S : BitVec 64} {e : EnvImg} {F : SepProp} (hm : m ⊨ EnvCells S e ∗ F)
    (h1 : e.ews ≠ []) (h2 : e.rws ≠ []) : e.eb ≠ e.rb := by
  intro heq
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨w', ws', hw'⟩ := List.exists_cons_of_ne_nil h2
  refine sat_false hm ?_ (sep_left_false (Q := ?Q) (byte_clash (a := e.eb + 0#64) (v := w.extractLsb' 0 8)
    (w := w'.extractLsb' 0 8)))
  delta EnvCells
  rw [hw, hw', ← heq, pointsToWords64_cons, pointsToWords64_cons]
  delta pointsTo64
  xent

/-- The environment's cells but ENV's words. -/
def RestE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def RestR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem env_cells_e (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ RestE S e := by
  delta EnvCells RestE
  simp only [sepConj_assoc, sepConj_left_comm, sepConj_comm]

theorem env_cells_r (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ RestR S e := by
  delta EnvCells RestR
  simp only [sepConj_assoc, sepConj_left_comm, sepConj_comm]

theorem ofNat8 (o : Nat) : BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

theorem crec_atGr {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx)
    (hne : e.rws ≠ [] → e.eb ≠ e.rb) :
    ∃ o base ws lim Rest, rax = base + BitVec.ofNat 64 o * 8#64 ∧ rdx = base ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ areaWs e base = ws ∧ (base = e.eb ∨ base = e.rb) ∧ 0 < base.toNat ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ WrOK base (8 * ws.length) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  obtain ⟨o, ⟨hax, hdx, hok⟩ | ⟨hax, hdx, hok⟩⟩ := h
  · refine ⟨o, e.eb, e.ews, e.et, RestE S e, by rw [hax, ofNat8], hdx, hok, hr.et_le, ?_, Or.inl rfl,
      hr.eb_geom.1, hr.eb_geom.2, hacc.1, env_cells_e S e⟩
    delta areaWs; simp
  · have hrne : e.rws ≠ [] := by
      intro h0; have := hok.1; have := hr.rt_le; rw [h0] at *; simp at *; lia
    refine ⟨o, e.rb, e.rws, e.rt, RestR S e, by rw [hax, ofNat8], hdx, hok, hr.rt_le, ?_, Or.inr rfl,
      hr.rb_geom.1, (Nat.le_of_lt hr.rb_geom.2), hacc.2.2.2, env_cells_r S e⟩
    delta areaWs; simp [Ne.symm (hne hrne)]

end EnvAreas

/-- A stretch of code that touches one part `A` of the memory: the rest `F` under one name. -/
theorem wpS_apartGr [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} (A : SepProp)
    (h : P ⊢ A ∗ F) (k : ∀ F' : SepProp, F' = F → wpS p Q E s (Satisfies (A ∗ F'))) : wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono h hm) (k F rfl)

/-- A register rewritten in the state of a `wpS` goal. -/
theorem wpS_rax_rdxGr [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : DataMem → Prop} {a d : BitVec 64} (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (hw : wpS p Q E { s with regs := { s.regs with rax := ⟨a⟩, rdx := ⟨d⟩ } } P) : wpS p Q E s P := by
  have e : ({ s with regs := { s.regs with rax := ⟨a⟩, rdx := ⟨d⟩ } } : MachineData) = s := by
    rw [← ha, ← hd]
  rw [e] at hw; exact hw

section GrowsFrame
variable [XHost]

/-- `FrameG2` at the locals' base `b = t.rsp - 88`. -/
def FrameSGr (ra : Int64) (t : MachineData) (b : BitVec 64) (G : SepProp) : SepProp :=
  ((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (b ↦₆₄ t.regs.rdi.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ G ∗ ((b + 40#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (b + 48#64) 8

theorem frame_relG2Gr {ra : Int64} {t : MachineData} {b : BitVec 64} {g : Nat} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    Guard.FrameG2 ra t g = FrameSGr ra t b ((b + 32#64) ↦₆₄ BitVec.ofNat 64 g) := by
  delta Guard.FrameG2 FrameSGr
  rw [hb]
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 88#64 - 80#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 88#64 - 72#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 88#64 - 64#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 88#64 - 56#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 88#64 - 48#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 88#64 - 40#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-- `Body.BFrame` at the locals' base `b = t.rsp - 88`, its 56 bytes of locals cut at the frame's words. -/
theorem bframe_atGr {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 88#64) :
    Body.BFrame ra t = (((b + 88#64) ↦₆₄ ra.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8) := by
  delta Body.BFrame
  rw [hb]
  have e1 : b + 88#64 - 8#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 88#64 - 16#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 88#64 - 24#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 88#64 - 32#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 88#64 - 88#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, msplitGr b 56 8 48 rfl (b + 8#64) rfl (by decide),
    msplitGr (b + 8#64) 48 8 40 rfl (b + 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplitGr (b + 16#64) 40 8 32 rfl (b + 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplitGr (b + 24#64) 32 8 24 rfl (b + 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplitGr (b + 32#64) 24 8 16 rfl (b + 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
    msplitGr (b + 40#64) 16 8 8 rfl (b + 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]

theorem p32_nilGr (a : BitVec 64) : X86WP.Heap.pointsToWords32 a [] = emp := rfl

theorem t_of_sGr {s t : BitVec 64} (h : s = t - 88#64) : t = s + 88#64 := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end GrowsFrame

end ConLecheX86.F2.Prove.F7.Infer.Guard.Grows

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer Grows

section Machine
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
/-- **The region `.grows`** (to `infer_guard__gopen`, then the loop `open_runs` to `infer_guard__gopened`). -/
theorem r_grows {k : Nat} (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GArg)
    (R : SepProp) (ra : Int64) (t : MachineData) (hopen : OpenedGoal W K n y R ra t)
    {nl ni nf : Nat} (hnl : nl + 512 ≤ cStackSlack) (hni : ni + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack)
    (hilp : (instLPK W nl).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hil : (GuardSig.instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (o : Nat) (cvT : CValH) (caps : IndCapsH) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 : Nat)
    (g : Handle) (gs : Level) :
    (cuts W K n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.grows o cvT caps σ1 x1 φ1 g gs) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12⟩, fx, hM, hgs, hg32, hzn, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ := hpre
  obtain ⟨hA, hus, hCr, hir, hlls, hDr⟩ := fx.regs
  have hD' : t.regs.r8.toBitVec = BitVec.ofNat 64 y.a.D := by rw [← hDr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨o', p, c0, hrcx, hrdx, hrax, hcrec0, hname0, hkind0, hc50, hp0, hpw, htab⟩ := fx.tab
  have hS : y.S = s.regs.r14.toBitVec := by rw [← fx.S, h14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [← fx.B, h15]
  have hb := t_of_sGr hsp
  have henv : x1.env = y.x.env := hgeo1.2.2.1
  have hka1 : KAcc (KView.withEnv W) y.S y.B x1 := fx.acc.of_geom hgeo1
  have hEw : WrOK x1.env.eb (8 * x1.env.ews.length) := hka1.2.2.1.1
  have hr1 := hrep1.2.2.1.1
  have hel := hr1.ews_cap
  have heg := hr1.eb_geom
  have hetl := hr1.et_le
  have htw : 2 ≤ tableWords y.a.tb.numFields := by delta tableWords; lia
  replace hrax : y.a.A = x1.env.eb + BitVec.ofNat 64 (8 * p) := by rw [henv]; exact hrax
  replace htab : tableAt x1.env.ews p c0 = y.a.tb := by rw [henv]; exact htab
  replace hpw : p + tableWords y.a.tb.numFields ≤ x1.env.et := by rw [henv]; exact hpw
  have hA' : t.regs.rdi.toBitVec = x1.env.eb + BitVec.ofNat 64 p * 8#64 := by
    rw [hA, hrax]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hnf32 : y.a.tb.numFields < 2 ^ 32 := by
    rw [← htab]; exact Nat.mod_lt _ (by decide)
  have hi32 : y.a.i < 2 ^ 32 := Nat.lt_trans fx.ilt hnf32
  have hi' : t.regs.rcx.toBitVec = BitVec.ofNat 64 y.a.i := by
    apply BitVec.eq_of_toNat_eq; rw [hir, BitVec.toNat_ofNat]; lia
  have hrA : RdOK (x1.env.eb + BitVec.ofNat 64 p * 8#64) 4 := by
    refine RdOK.within_wr hEw ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hroom := fx.room
  have hlo := fx.lo
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ : StackAt 96 t.regs.rsp.toBitVec := fx.area.guard (by lia)
  have e96 : t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e96] at hsr hsw
  rw [frame_relG2Gr hb, ← hsp]
  simp only [FrameSGr, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
  rw [show (KView.withEnv W).envCells y.S y.B x1.env = EnvCells y.S x1.env from rfl]
  delta EnvCells
  simp only [hS, hB]
  rw [hA', hi', hD']
  xrun hk stops ["infer_guard__gopen"]
  have hp8 : (BitVec.ofNat 64 p * 8#64).toNat / 8 = p := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by have := fx.al; lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← e96]; exact fx.area.below (by lia)
  obtain ⟨vn, hvn⟩ := fx.ctor
  have hft : fuelTop = 4611686018427387904 := rfl
  have hyt := fx.top
  refine wpS_callEnvFindGr W (F := ?F0) (by xtgt) hef y x1 σ1 φ1 emp y.a.tb.ctor ?hmem hS.symm hB.symm ?hrdi
    ⟨vn, hext1.node? hvn⟩ hrep1 (by lia) hka1 harea8
    (by show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) hal0 hdf ?hret ?hend
  case hmem =>
    simp only [KAt, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B x1.env = EnvCells y.S x1.env from rfl]
    delta EnvCells
    simp only [hS, hB]
    xent
  case hrdi =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32
      (x1.env.ews.getD ((BitVec.ofNat 64 p * 8#64).toNat / 8) 0#64))).toNat = y.a.tb.ctor
    rw [hp8, sw_lowGr, ← htab]; rfl
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [guardC2_outcome]
    exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyGr hm' (by xent))
  case hret =>
  intro s' φ' hφ' hans hdi h9 h10 h11
  have hφ'1 : φ' ≤ y.φ := Nat.le_trans hφ' hφ1
  rcases hfind : y.fe.findV σ1.store y.a.tb.ctor with _ | c
  ·
    simp only [FindAnsGr, hfind] at hans
    obtain ⟨hax, hdx⟩ := hans
    refine wpS_rax_rdxGr hax hdx ?_
    simp only [KAt, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    xrun hk stops ["infer_guard__gopen"]
    xend
    rw [guardC2_outcome]
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept
      (end_anyGr hm (by xent))
  · simp only [FindAnsGr, hfind] at hans
    have hne : x1.env.rws ≠ [] → x1.env.eb ≠ x1.env.rb := fun h2 =>
      env_ne (SepProp.Satisfies.mono (by
        simp only [kcells_def]
        rw [show (KView.withEnv W).envCells y.S y.B x1.env = EnvCells y.S x1.env from rfl]
        xent) hmem) (List.ne_nil_of_length_pos (by have := hr1.et_pos; lia)) h2
    obtain ⟨oc, base, ws, lim, Rest, hax, hdx, hok, hlimw, harw, hbase, hb0, hbw, hbW, hcells⟩ :=
      crec_atGr (S := y.S) hr1 hka1.2.2.1 hans hne
    refine wpS_rax_rdxGr hax hdx ?_
    simp only [KAt, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B x1.env = EnvCells y.S x1.env from rfl, hcells]
    simp only [hS, hB]
    have ho6 := hok.1
    have hoc : (BitVec.ofNat 64 oc * 8#64).toNat = 8 * oc := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    have hrd : ∀ d, d + 4 ≤ 48 → RdOK (base + BitVec.ofNat 64 oc * 8#64 + BitVec.ofNat 64 d) 4 := by
      intro d hd
      refine RdOK.within_wr hbW ?_
      rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_add, hoc,
        BitVec.toNat_ofNat]
      lia
    have hr12 := hrd 12 (by decide)
    have hr16 := hrd 16 (by decide)
    have hLA := hok.2.2.1
    obtain ⟨q, hqd⟩ : ∃ q, fld (ws.getD (oc + 1) 0) 32 32 = q := ⟨_, rfl⟩
    rw [hqd] at hLA
    have hq32 : q < 2 ^ 32 := hqd ▸ Nat.mod_lt _ (by decide)
    obtain ⟨hql, hql0, hqli⟩ := hLA
    have hlw : listWords c.cv.lps.length = (c.cv.lps.length + 2) / 2 := rfl
    have hocN : (BitVec.ofNat 64 oc).toNat = oc := by rw [BitVec.toNat_ofNat]; lia
    have hqN : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((BitVec.ofNat 64 oc).toNat + 1) 0#64 >>> 32))).toNat = q := by
      rw [hocN, ← hqd]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change _ = (ws.getD (oc + 1) 0#64).toNat / 2 ^ 32 % 2 ^ 32
      lia
    obtain ⟨u, hu⟩ : ∃ u : Nat, y.a.us = u := ⟨_, rfl⟩
    have hus1 : t.regs.rsi.toBitVec.toNat = u := hu ▸ hus
    obtain ⟨usL, husL⟩ := Option.isSome_iff_exists.1 hlls
    have husL1 : σ1.store.viewLs? u = some usL := hu ▸ hext1.viewLs? husL
    obtain ⟨hFl, hu1, hutop, htoplen, htop32⟩ := ls_factsGr hrep1.1 husL1
    have hBr1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hka1.1.2.1
    have hX8 : (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((BitVec.ofNat 64 oc).toNat + 1) 0#64 >>> 32)) * 8#64).toNat = 8 * q := by
      rw [BitVec.toNat_mul, hqN, BitVec.toNat_ofNat]; lia
    have hrq : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((BitVec.ofNat 64 oc).toNat + 1) 0#64 >>> 32)) * 8#64) 4 := by
      refine RdOK.within_wr hbW ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, hX8]
      lia
    have hrus : RdOK (s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 8#64) 8 := by
      refine RdOK.within hBr1 ?_
      rw [BitVec.add_assoc, BitVec.add_comm s.regs.r15.toBitVec, BitVec.add_sub_cancel, BitVec.toNat_add,
        BitVec.toNat_mul, hus1]
      simp only [BitVec.toNat_ofNat]
      lia
    xnormt
    xstep 2
    case ht =>
      rename_i h0
      exfalso
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, hoc] at this
      simp only [BitVec.toNat_ofNat] at this
      lia
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := base + BitVec.ofNat 64 oc * 8#64 + 12#64) (v := BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 oc).toNat + 1) 0#64 >>> 32))
      (MemRd.of_words64_ix_at (a := base) (idx := BitVec.ofNat 64 oc) (c := 12) (j := (BitVec.ofNat 64 oc).toNat + 1) (o := 4) rfl rfl rfl rfl (by xent) (by decide) (by lia)) (fun re1 => ?_)
    xstep 1
    clear re1
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x1.img.us) (by xent) hBr1 (fun hUg => ?_)
    obtain ⟨ru2, au2⟩ := hUg.pair t.regs.rsi.toBitVec 8 2 rfl (by rw [hus1]; lia)
    xrun hk stops ["infer_guard__gopen"]
    have hXq : BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((BitVec.ofNat 64 oc).toNat + 1) 0#64 >>> 32)) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hqN, BitVec.toNat_ofNat]; lia)
    have hq8 : (BitVec.ofNat 64 q * 8#64).toNat / 8 = q := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    have ho16 : (BitVec.ofNat 64 oc * 8#64 + 16#64).toNat / 8 = oc + 2 := by
      rw [BitVec.toNat_add, hoc, BitVec.toNat_ofNat]; lia
    have hW1 : u64At x1.img.us (t.regs.rsi.toBitVec.toNat + 2) = BitVec.ofNat 64 usL.length := by
      rw [hus1]; exact hFl.1
    rw [hXq, hq8, ho16, hW1]
    have h8N : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD q 0#64))).toNat = c.cv.lps.length := by
      rw [← hql0]
      simp only [BitVec.toNat_setWidth]
      change _ = (ws.getD q 0#64).toNat / 2 ^ 0 % 2 ^ 32
      lia
    have hcN : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (oc + 2) 0#64))).toNat = c.cv.type := by
      rw [← hok.2.2.2.1]
      simp only [BitVec.toNat_setWidth]
      change _ = (ws.getD (oc + 2) 0#64).toNat / 2 ^ 0 % 2 ^ 32
      lia
    have hLN : (BitVec.ofNat 64 usL.length).toNat = usL.length := by rw [BitVec.toNat_ofNat]; lia
    have htyS : (σ1.store.decodeE c.cv.type).isSome := hrep1.2.2.1.types _ _ hfind
    have hφ't : φ' ≤ fuelTop := Nat.le_trans hφ'1 hyt
    xcallKX2 hilp with ({ y with x := x1, σ := σ1, φ := φ', a :=
        (⟨.env base (2 * q + 1), .arena (u + 4), c.cv.lps, usL, c.cv.type⟩ : ILA) } :
        KArgs (KView.withEnv W) ILA) (frame := F2)
    case hmem =>
      simp only [KAt, ila_xcellsG, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def,
        StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B x1.env = EnvCells y.S x1.env from rfl, hcells]
      simp only [hS, hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, htyS⟩
      · show base + BitVec.ofNat 64 q * 8#64 + 4#64 = base + BitVec.ofNat 64 (4 * (2 * q + 1))
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        lia
      · show s.regs.r15.toBitVec + t.regs.rsi.toBitVec * 4#64 + 16#64 =
          s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (u + 4))
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, hus1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        lia
      · exact cmova_minG h8N hLN
      · exact hcN
      · intro v hv
        exact ls_decodesG hrep1.1.wf husL1 v (List.mem_of_mem_take hv)
    case hxi =>
      have hmin1 : min c.cv.lps.length usL.length ≤ c.cv.lps.length := Nat.min_le_left _ _
      have hmin2 : min c.cv.lps.length usL.length ≤ usL.length := Nat.min_le_right _ _
      refine ⟨⟨hbase, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show 2 * q + 1 + min c.cv.lps.length usL.length ≤ 2 * (areaWs x1.env base).length
        rw [harw]; lia
      · intro i hi
        replace hi : i < min c.cv.lps.length usL.length := hi
        have h1 := hqli i (by lia)
        show (areaWs x1.env base |>.getD ((2 * q + 1 + i) / 2) 0#64).toNat /
          2 ^ (32 * ((2 * q + 1 + i) % 2)) % 2 ^ 32 = c.cv.lps.getD i 0
        have e1 : (2 * q + 1 + i) / 2 = q + (i + 1) / 2 := by lia
        have e2 : (2 * q + 1 + i) % 2 = (i + 1) % 2 := by lia
        rw [harw, e1, e2]
        exact h1.trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := c.cv.lps) (i := i)
          (by lia), Option.getD_some])
      · show u + 4 + min c.cv.lps.length usL.length ≤ x1.img.top
        lia
      · intro i hi
        replace hi : i < min c.cv.lps.length usL.length := hi
        have h1 := hFl.2 i (by lia)
        show (x1.img.us.getD (u + 4 + i) 0).toNat = usL.getD i 0
        exact h1.trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := usL) (i := i)
          (by lia), Option.getD_some])
    case hrep => exact hrep1
    case hn => exact hφ't
    case htop => exact hφ't
    case hlo => exact hlo
    case hneed => show y.lo.toNat + nl + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => exact ⟨trivial, trivial⟩
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyGr hm' (by xent))
    case hret =>
    intro s2 cty σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    replace hm2 : Red.instLPHF2 c.cv.lps usL c.cv.type σ1 = .ok (cty, σ2) := hm2
    obtain ⟨hax2, hlv2⟩ := hres2
    replace hrep2 : KRep (KView.withEnv W) y.fe x2 σ2 := hrep2
    replace hgeo2 : KGeom (KView.withEnv W) x1 x2 := hgeo2
    replace hext2 : σ1.store.Ext σ2.store := hext2
    replace hφ2 : φ2 ≤ φ' := hφ2
    have hx2e : x2.env = x1.env := hgeo2.2.2.1
    have hS4 : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hka1.1.1
    have hpN : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat]; lia
    have hrA8 : RdOK (x1.env.eb + BitVec.ofNat 64 p * 8#64 + 8#64) 4 := by
      refine RdOK.within_wr hEw ?_
      rw [BitVec.add_assoc, BitVec.add_comm x1.env.eb, BitVec.add_sub_cancel]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    simp only [KAt, ila_xcellsG, kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def,
      StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B x2.env = EnvCells y.S x2.env from rfl, hx2e]
    delta EnvCells
    simp only [hS, hB]
    xstep 21
    case ht =>
      xend
      rw [guardC2_outcome]
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
        (end_anyGr hm (by xent))
    case ht =>
      xend
      rw [guardC2_outcome]
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
        (end_anyGr hm (by xent))
    case ht =>
      xend
      rw [guardC2_outcome]
      exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept
        (end_anyGr hm (by xent))
    rename_i hbD hb1 hb2
    have hD29 : y.a.D < 2 ^ 29 := by
      have h := hDr
      rw [hD', BitVec.toNat_ofNat] at h
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hbD
      lia
    have hp18 : (BitVec.ofNat 64 p * 8#64 + 8#64).toNat / 8 = p + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hnPv : fld (x1.env.ews.getD (p + 1) 0) 0 32 = y.a.tb.numParams := by rw [← htab]; rfl
    obtain ⟨nP, hnP⟩ : ∃ nP, y.a.tb.numParams = nP := ⟨_, rfl⟩
    rw [hnP] at hnPv
    have hnP32 : nP < 2 ^ 32 := hnPv ▸ Nat.mod_lt _ (by decide)
    have hnPq : BitVec.setWidth 64 (BitVec.setWidth 32 (x1.env.ews.getD (p + 1) 0#64)) = BitVec.ofNat 64 nP := by
      apply BitVec.eq_of_toNat_eq
      rw [← hnPv]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      change _ = (x1.env.ews.getD (p + 1) 0#64).toNat / 2 ^ 0 % 2 ^ 32 % 2 ^ 64
      lia
    have hgz := gZ_facts hnP32 hi32
    have hrcx : BitVec.ofNat 64 y.a.i <<< 4 + (BitVec.ofNat 64 nP * 4#64 + 15#64 &&& 18446744073709551600#64) +
        80#64 = BitVec.ofNat 64 (gZ nP y.a.i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, and_m16G, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]
      have hgzd : gZ nP y.a.i = (4 * nP + 15) / 16 * 16 + 16 * y.a.i + 80 := rfl
      lia
    rw [hp18, hnPq, hrcx] at hb2 ⊢
    have hl1 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hb1; lia
    have hl2 : gZ nP y.a.i ≤ s.regs.rsp.toBitVec.toNat - y.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_ofNat] at hb2; lia
    have hloN := y.lo.isLt
    have hXN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i)).toNat =
        s.regs.rsp.toBitVec.toNat - gZ nP y.a.i := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hWb : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i)) 56 := by
      obtain ⟨-, -, hw⟩ := fx.area
      refine hw.within ?_
      rw [BitVec.toNat_sub, hXN]
      lia
    rw [memRegion_split_below (n := gZ nP y.a.i) (lo := y.lo) (r := s.regs.rsp.toBitVec) (by lia),
      msplitGr (s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i)) (gZ nP y.a.i) 56 (gZ nP y.a.i - 56) (by lia)
        _ rfl (by lia)]
    refine wpS_apartGr (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i)) 56) (by xent) (fun Rest hRest => ?_)
    xrun hk stops ["infer_guard__gopen"]
    subst hRest
    have hob : s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i) = obp t nP y.a.i := by
      delta obp; rw [hsp]
    have hlt2 : cty < 2 ^ 32 := LiveE.lt32 hrep2.1.wf2 hlv2
    have hIL : instLevelParamsHF2 c.cv.lps y.a.us c.cv.type σ1 = .ok (cty, σ2) := by
      show (Red.lsView y.a.us >>= fun usL => Red.instLPHF2 c.cv.lps usL c.cv.type) σ1 = _
      rw [run_bind_ok (lsView_runGr (by rw [hu]; exact husL1))]
      exact hm2
    refine exit_runs (fun m hm => runs_trans (open_runs W K hk n y R ra t hopen hni hnf hil hCF hco nP g gs 0 [] cty σ2
      x2 φ2 ?_ ?_) (fun st hst => Runs.done (Or.inl hst)))
    · refine ⟨hob, hob, ?_, ?_, h12, rfl, hkept, h14, h15, fx.S, fx.B, fx.al, fx.area, fx.lo, ?_, ?_, fx.rank, fx.top,
        hi32, hnP.symm, hnP32, Nat.zero_le _, rfl, hD29, ?_, hlv2, fun v hv => absurd hv (List.not_mem_nil), hg32,
        ConLecheX86.Link.decodeL_ext hext2 hgs, hzn, hrep2, hgeo1.trans hgeo2, (Grown.refl y.σ).step (hext1.trans hext2),
        Nat.le_trans hφ2 hφ'1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), fx.acc⟩
      · show s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i) + BitVec.ofNat 64 y.a.i <<< 4 + 80#64 =
          obp t nP y.a.i + BitVec.ofNat 64 (80 + 16 * y.a.i)
        rw [hob, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = cty
        have hax2' : s2.regs.rax.toBitVec.toNat = cty := hax2
        have hlt2' := natLTGr hlt2
        simp only [BitVec.toNat_setWidth]
        lia
      · rw [← hob, hXN]; lia
      · rw [← hob, hXN]; lia
      · refine (RunsTo.start _ y.σ).step ?_ (hext1.trans hext2)
        rw [show checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ = _ from hM,
          rowsPart_found (en := y.a.tb.entryH y.a.i) hfind, run_bind_ok hIL, Nat.sub_zero, ← hnP]
        rfl
    · refine SepProp.Satisfies.mono ?_ hm
      have hc80 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i) + 56#64 + BitVec.ofNat 64 (24 + 16 * y.a.i) =
          s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i) + BitVec.ofNat 64 (80 + 16 * y.a.i) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      have hgzd : gZ nP y.a.i = (4 * nP + 15) / 16 * 16 + 16 * y.a.i + 80 := rfl
      rw [msplitGr (s.regs.rsp.toBitVec - BitVec.ofNat 64 (gZ nP y.a.i) + 56#64) (gZ nP y.a.i - 56)
        (24 + 16 * y.a.i) ((4 * nP + 15) / 16 * 16) (by lia) _ hc80 (by lia)]
      delta OMem oac
      rw [← hob, bframe_atGr hb, hXN]
      simp only [List.reverse_nil, List.map_nil, p32_nilGr, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero,
        kcells_def, knotWords_def, limitCell_def, fuelCell_def, towerCell_def, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B x2.env = EnvCells y.S x2.env from rfl, hx2e]
      delta EnvCells
      simp only [hS, hB]
      xent

end Machine

end ConLecheX86.F2.Prove.F7.Infer.Guard
