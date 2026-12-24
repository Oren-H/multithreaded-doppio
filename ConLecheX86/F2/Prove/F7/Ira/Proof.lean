import ConLecheX86.F2.Prove.F7.Ira.Code
import ConLecheX86.F2.Prove.F7.Ira.Tail
import ConLecheX86.F2.Prove.F7.Ira.Ret
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.RecEtaTeleC
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenRecs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Ira.Proof
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Ira.Code

/-! ## The model's runs -/

theorem readS_run {α : Type} {f : Store → Option α} {σ : RState} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem appFn_run {σ : RState} {e h : Handle} (hfn : Red.appFnS σ.store e = some h) :
    Red.appFn e σ = .ok (h, σ) := readS_run (f := fun st => Red.appFnS st e) hfn

theorem view_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.view h σ = .ok (v, σ) := readS_run (f := fun st => st.viewE? h) hv

theorem numArgs_run {σ : RState} {e : Handle} {na : Nat} (hna : Red.numArgsS σ.store e 0 = some na) :
    Red.numArgs e σ = .ok (na, σ) := readS_run (f := fun st => Red.numArgsS st e 0) hna

theorem lsLen_run {σ : RState} {us : Handle} {nus : Nat} (hnus : σ.store.lsLen? us = some nus) :
    Red.lsLen us σ = .ok (nus, σ) := readS_run (f := fun st => st.lsLen? us) hnus

theorem findC_run (fe : EnvV) (c : Handle) (σ : RState) :
    Red.findC fe c σ = .ok (fe.findV σ.store c, σ) := by
  simp [Red.findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem appArgsArr_run {σ : RState} {e : Handle} {args : List Handle}
    (h : Red.appArgsAccS σ.store e [] = some args) : Red.appArgsArr e σ = .ok (args.toArray, σ) := by
  unfold Red.appArgsArr Red.appArgs
  rw [RM.bind_ok (readS_run (f := fun st => Red.appArgsAccS st e []) h)]
  rfl

/-- The head is not a constant: none. -/
theorem run_notconst {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {e h : Handle} {σ : RState} {v : NodeE}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some v) (hnc : ∀ c us, v ≠ .const c us) :
    iotaRecAtHF2 fe eg k d e σ = .ok (none, σ) := by
  unfold iotaRecAtHF2
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

/-- The head's name is not a recursor of the view: none. -/
theorem run_norec {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {e h c us : Handle} {σ : RState}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hnr : ∀ cv mI rP isK rules, fe.findV σ.store c ≠ some (.recInfo cv mI rP isK rules)) :
    iotaRecAtHF2 fe eg k d e σ = .ok (none, σ) := by
  unfold iotaRecAtHF2
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (view_run hv)]
  dsimp only
  rw [RM.bind_ok (findC_run fe c σ)]
  cases hf : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | recInfo cv mI rP isK rules => exact absurd hf (hnr cv mI rP isK rules)
    | _ => rfl

/-- A recursor at the head: the two counts decide. -/
theorem run_rec {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {e h c us : Handle} {σ : RState}
    {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {na nus : Nat}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo cv mI rP isK rules))
    (hna : Red.numArgsS σ.store e 0 = some na) (hnus : σ.store.lsLen? us = some nus) :
    iotaRecAtHF2 fe eg k d e σ =
      (if na = mI + 1 ∧ nus = cv.lps.length then
        (Red.appArgsArr e >>= fun args => iotaRecHF2 fe eg k d c us cv mI rP isK rules args)
      else pure none) σ := by
  unfold iotaRecAtHF2
  rw [RM.bind_ok (appFn_run hfn), RM.bind_ok (view_run hv)]
  dsimp only
  rw [RM.bind_ok (findC_run fe c σ), hf]
  dsimp only
  rw [RM.bind_ok (numArgs_run hna), RM.bind_ok (lsLen_run hnus)]

theorem run_ne {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {e h c us : Handle} {σ : RState}
    {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {na nus : Nat}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo cv mI rP isK rules))
    (hna : Red.numArgsS σ.store e 0 = some na) (hnus : σ.store.lsLen? us = some nus)
    (hne : ¬ (na = mI + 1 ∧ nus = cv.lps.length)) :
    iotaRecAtHF2 fe eg k d e σ = .ok (none, σ) := by
  rw [run_rec hfn hv hf hna hnus, if_neg hne]
  rfl

theorem run_go {fe : EnvV} {eg : Bool} {k : KnotH} {d : Nat} {e h c us : Handle} {σ : RState}
    {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH} {na : Nat} {args : List Handle}
    (hfn : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.recInfo cv mI rP isK rules))
    (hna : Red.numArgsS σ.store e 0 = some na) (hnus : σ.store.lsLen? us = some cv.lps.length)
    (heq : na = mI + 1) (hargs : Red.appArgsAccS σ.store e [] = some args) :
    iotaRecAtHF2 fe eg k d e σ = iotaRecHF2 fe eg k d c us cv mI rP isK rules args.toArray σ := by
  rw [run_rec hfn hv hf hna hnus, if_pos ⟨heq, rfl⟩, RM.bind_ok (appArgsArr_run hargs)]

/-! ## Facts of the store -/

/-- The number of arguments of a spine is at most its handle (each step goes to a smaller handle). -/
theorem numArgs_le {st : Store} : ∀ (h : Handle) {k : Nat}, Red.numArgsS st h 0 = some k → k ≤ h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k hk
    rcases ConLecheX86.Prove.F5.Spine.numArgsS_cases hk with ⟨v, -, -, rfl⟩ | ⟨f, a, -, hf, h1, hk'⟩
    · exact Nat.zero_le _
    · have := ih f hf hk'
      lia

/-- The arguments of a live spine: as many as `numArgsS` counts, each live (or from the accumulator). -/
theorem args_facts {st : Store} (hwf : st.WF) : ∀ (h : Handle) {acc args : List Handle} {k : Nat},
    Red.appArgsAccS st h acc = some args → Red.numArgsS st h 0 = some k →
    args.length = acc.length + k ∧ ∀ a ∈ args, a ∈ acc ∨ LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args k ha hk
    rcases ConLecheX86.Prove.F5.Spine.numArgsS_cases hk with ⟨v, hv, hna, rfl⟩ | ⟨f, a, hv, hf, h1, hk'⟩
    · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna] at ha
      cases ha
      exact ⟨rfl, fun a ha => Or.inl ha⟩
    · rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at ha
      obtain ⟨hl, hm⟩ := ih f hf ha hk'
      obtain ⟨-, -, -, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hwf hv
      refine ⟨by rw [hl]; simp only [List.length_cons]; lia, ?_⟩
      intro b hb
      rcases hm b hb with hb' | hb'
      · rcases List.mem_cons.mp hb' with rfl | hb''
        · exact Or.inr hla
        · exact Or.inl hb''
      · exact Or.inr hb'

/-- A constant node: its name is a NAME node, its level list a level-list node whose word 1 is its length. -/
theorem const_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h c us : Handle}
    (hv : st.viewE? h = some (.const c us)) :
    (∃ v, st.node? c = some (.n v)) ∧ c < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      ∃ l, st.viewLs? us = some l ∧ us + 2 < img.us.length ∧
        u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  have hwf := hok.wf
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨N, Us, hN, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnc : ∃ v, st.node? c = some (.n v) := by
    rw [Store.decodeN.eq_def] at hN
    split at hN
    · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
    · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
    · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
    · cases hN
  obtain ⟨vc, hvc⟩ := hnc
  have hc32 := (handle_bounds hwf hvc).2
  obtain ⟨l, hl⟩ : ∃ l, st.viewLs? us = some l := by
    unfold Store.decodeLs at hU
    split at hU
    · rename_i l hl; exact ⟨l, hl⟩
    · cases hU
  have hnl : st.node? us = some (.ls l) := by
    unfold Store.viewLs? at hl
    split at hl
    · rename_i w hw; cases hl; exact hw
    · cases hl
  have hu32 := (handle_bounds hwf hnl).2
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnl
  have hF := (hok.arena.node us ent hent).2
  have hfit := hwf.fits us ent hent
  have hsp := hok.wf2.span us ent hent
  have h2 := ConLecheX86.F2.Prove.F5.Spine.three_le_units ent.node
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF hfit hsp h2
  simp only [Node.fits, decide_eq_true_eq] at hfit
  refine ⟨⟨vc, hvc⟩, hc32, hu32, l, hl, ?_, hF.1, hfit⟩
  simp only [Handle] at hsp ⊢
  lia

/-- A constant node spans four units at least (it is not a 12-byte node: twice its two words). -/
theorem const_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h c us : Handle}
    (hv : st.viewE? h = some (.const c us)) : h + 4 ≤ img.us.length := by
  have hn := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have h1 := hok.wf2.span h ent hent
  have h2 := two_le_words ent.node
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at h1 h2
  have hu : (Node.e (.const c us)).units = 2 * (Node.e (.const c us)).words := rfl
  rw [hu] at h1
  simp only [Handle] at h1 ⊢
  lia

/-- The two units of word 1 of a constant node: its name (unit `h + 2`) and its level list (unit `h + 3`). -/
theorem const_units {us : List (BitVec 32)} {h c u : Nat} (hp : u64At us (h + 2) = pack c u) (hc : c < 2 ^ 32)
    (hu : u < 2 ^ 32) : us.getD (h + 2) 0#32 = BitVec.ofNat 32 c ∧ us.getD (h + 3) 0#32 = BitVec.ofNat 32 u := by
  have hpn : (pack c u).toNat = c + u * 2 ^ 32 := by
    first
      | exact Store.pack_toNat hc hu
      | exact pack_toNat hc hu
  have e1 := ConLecheX86.Prove.Store.WordsU.u64At_lo us (h + 2)
  have e2 := ConLecheX86.Prove.Store.WordsU.u64At_hi us (h + 2)
  rw [hp] at e1 e2
  refine ⟨e1.symm.trans ?_, e2.symm.trans ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hpn, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    lia
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hpn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_mul_div_right _ _ (show 0 < 2 ^ 32 by lia), Nat.div_eq_of_lt hc, Nat.zero_add]
    all_goals lia

/-- The low unit of a word that holds a count below `2 ^ 32`: the count. -/
theorem u64_lo_count {us : List (BitVec 32)} {j v : Nat} (hw : u64At us j = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    us.getD j 0#32 = BitVec.ofNat 32 v := by
  have e1 := ConLecheX86.Prove.Store.WordsU.u64At_lo us j
  rw [hw] at e1
  refine e1.symm.trans ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  lia

/-- `lsLen?` of a level-list node. -/
theorem lsLen_of {st : Store} {us : Handle} {l : List Handle} (hl : st.viewLs? us = some l) :
    st.lsLen? us = some l.length := by
  simp [Store.lsLen?, hl]

/-- A constant the view finds under a name node has that name. -/
theorem findV_name {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {n : Handle}
    (hn : ∃ v, st.node? n = some (.n v)) {c : CInfoH} (hf : V.findV st n = some c) : c.cv.name = n := by
  obtain ⟨v, hv⟩ := hn
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    cases hf
    have := List.find?_some hc'
    simpa using this
  · unfold EnvT.findH at hf
    split at hf
    · rename_i i hi
      exact hr.name n v i c hv hi (by simpa using hf)
    · cases hf

theorem crec_gen [XHost] {st : Store} {V : EnvV} {img : StoreImg2} (S : BitVec 64) {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hA : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat) (Oth : SepProp),
      rax.toNat = rdx.toNat + 8 * o ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      rdx.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ 0 < rdx.toNat ∧ WrOK rdx (8 * ws.length) ∧
      EnvCells S e = (rdx ↦₆₄* ws) ∗ Oth := by
  obtain ⟨o, ⟨hax, hdx, hcr⟩ | ⟨hax, hdx, hcr⟩⟩ := hc
  · subst hdx
    have hg := hR.eb_geom
    have hl := hR.et_le
    have h6 := hcr.1
    refine ⟨e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, hcr, hl, hg.2, hg.1, hA.1, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl
  · subst hdx
    have hg := hR.rb_geom
    have hl := hR.rt_le
    have h6 := hcr.1
    refine ⟨e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, hcr, hl, Nat.le_of_lt hg.2, hg.1,
      hA.2.2.2, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [EnvCells]; ac_rfl

/-- The kind byte 6 is a recursor's, with its major index. -/
theorem rec_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : BitVec.setWidth 8 (ws.getD o 0#64) = 6#8) :
    ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules ∧ fld (ws.getD (o + 3) 0) 0 32 = mI := by
  have hk : kindOf ws o = 6 := by
    have := congrArg BitVec.toNat hb
    rw [ConLecheX86.Prove.F5.Spine.tag_byte] at this
    exact this
  rw [hc.kind] at hk
  obtain ⟨cv, mI, rP, isK, rules, rfl⟩ := ckOf_eq_rec.1 hk
  obtain ⟨-, -, -, -, -, -, hmI, -⟩ := hc
  exact ⟨cv, mI, rP, isK, rules, rfl, hmI⟩

/-- A kind byte other than 6 is not a recursor's. -/
theorem not_rec_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : (BitVec.setWidth 8 (ws.getD o 0#64) == 6#8) = false) :
    ∀ cv mI rP isK rules, c ≠ .recInfo cv mI rP isK rules := by
  rintro cv mI rP isK rules rfl
  have hk := hc.kind
  simp only [ckOf, kindOf] at hk
  apply absurd hb
  simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
  apply BitVec.eq_of_toNat_eq
  rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact hk

theorem hi32_at' (ws : List (BitVec 64)) {n o : Nat} (hn : n = 8 * o + 4) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (n / 8) 0#64 >>> (8 * (n % 8))))).toNat =
      Store.fld (ws.getD o 0#64) 32 32 := by
  have h1 : n / 8 = o := by lia
  have h2 : 8 * (n % 8) = 32 := by lia
  rw [h1, h2]
  have := (ws.getD o 0#64).isLt
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

/-- The literal word a register must hold for an indexed image read to resolve. -/
theorem toNat_lit {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]; lia

/-- A 32-bit move into a 64-bit register keeps a handle below `2 ^ 32` (stated here, not inside the region:
`omega` drops the bound when the context is deep). -/
theorem sw32_toNat {r : BitVec 64} {a : Nat} (h : r.toNat = a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = a := by
  simp only [BitVec.toNat_setWidth]
  lia

/-- The function's answer travels across the epilogue: `resOH` reads `rax` and nothing else, and the four
`popq` of `iota_rec_at__ret` do not touch it. -/
theorem resOH_of_rax {v : Option Handle} {σ' : RState} {a b : MachineData} (h : resOH v σ' a)
    (hr : b.regs.rax = a.regs.rax) : resOH v σ' b := by
  cases v <;> simp only [resOH, hr] <;> exact h

/-- A subtraction that does not borrow, on `toNat` (stated here for the same reason). -/
theorem sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.isLt
  have := b.isLt
  simp only [BitVec.toNat_sub]
  lia

theorem wpS_rd' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (SepProp.Satisfies P) a w v)
    (k : X86WP.MemRd (SepProp.Satisfies P) a w v → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := k hr

/-- The read itself: four bytes at `B + r * 4 + 8`, where `r` carries the unit number `a`: unit
`a + 2`. -/
theorem rd_lo32_at [XHost] {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} {a : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hr : r.toNat = a) (ha : a < 2 ^ 32) (hlt : a + 2 < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + 8#64) .W32 (us.getD (a + 2) 0#32) := by
  have hadr : B + r * 4#64 + 8#64 = B + BitVec.ofNat 64 (4 * (a + 2)) := by
    have h1 : r.toNat = a := hr
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hadr]
  have hr' := ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU (w := .W32) h (by decide) hlt
  have e : (us.getD (a + 2) 0#32).setWidth (Width.W32).bits = us.getD (a + 2) 0#32 := BitVec.setWidth_eq _
  rw [e] at hr'
  exact hr'

/-- Its access check, from the image's own read permission. -/
theorem rdok_lo32_at [XHost] {B r : BitVec 64} {us : List (BitVec 32)} {a : Nat} (hB : RdOK B (4 * us.length))
    (hr : r.toNat = a) (ha : a < 2 ^ 32) (hlt : a + 2 < us.length) : RdOK (B + r * 4#64 + 8#64) 4 := by
  refine RdOK.within hB ?_
  have h : (B + r * 4#64 + 8#64 - B).toNat = 4 * a + 8 := by
    have h1 : r.toNat = a := hr
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h]
  lia

/-- The low half of word `p` of a list, as a 4-byte load leaves it, against the view's `u32At`. -/
theorem lvl_lo32 {ws : List (BitVec 64)} {p : Nat} :
    (BitVec.setWidth 32 (ws.getD p 0#64)).toNat = u32At ws p 0 := by
  simp only [u32At, Store.fld, Nat.add_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_setWidth]
  first
    | rfl
    | simp
    | lia

/-! ## The frame of 56 bytes: four pushed words and three slots -/

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

/-- A give-up deep in the frame: the whole precondition is dropped into `anyHeap` and `R` is kept. `any_absorb
(any_frame hm)` peels one conjunct and is not enough once the frame carries the saved words, the environment's
cells and a read fact as well. -/
theorem end_any' {F R X : SepProp} {m : Mem 64} (hm : m ⊨ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono h hm
  rw [sepConj_comm R X] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

theorem buf_back [XHost] {lo bp : BitVec 64} {vs : List (BitVec 32)} {na : Nat} {F : SepProp}
    (hlen : vs.length = na) (hle : lo.toNat + WhnfCore.bufSz na ≤ bp.toNat) :
    memRegion lo ((bp - BitVec.ofNat 64 (WhnfCore.bufSz na)).toNat - lo.toNat) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (bp - BitVec.ofNat 64 (WhnfCore.bufSz na)) vs ∗
        (memRegion (bp - BitVec.ofNat 64 (WhnfCore.bufSz na) + BitVec.ofNat 64 (4 * na))
          (WhnfCore.bufSz na - 4 * na) ∗ F)) ⊢ memRegion lo (bp.toNat - lo.toNat) ∗ F := by
  have hb := bp.isLt
  have hge := WhnfCore.bufSz_ge na
  have hsz : WhnfCore.bufSz na < 2 ^ 64 := by lia
  have hsub : (bp - BitVec.ofNat 64 (WhnfCore.bufSz na)).toNat = bp.toNat - WhnfCore.bufSz na := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
    lia
  have hjoin := memRegion_split (bp - BitVec.ofNat 64 (WhnfCore.bufSz na)) (4 * na)
    (WhnfCore.bufSz na - 4 * na) (by lia)
  rw [show 4 * na + (WhnfCore.bufSz na - 4 * na) = WhnfCore.bufSz na from by lia] at hjoin
  have hw : ConLecheX86.Prove.Store.pointsToWords32 (bp - BitVec.ofNat 64 (WhnfCore.bufSz na)) vs ⊢
      memRegion (bp - BitVec.ofNat 64 (WhnfCore.bufSz na)) (4 * na) := by
    rw [← hlen]
    exact WhnfCore.words32_region _ vs (by lia)
  rw [hsub, memRegion_split_below (n := WhnfCore.bufSz na) hle, hjoin]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
  xent

/-! ## The region -/

inductive Cut | entry

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

def cuts (n : Nat) (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "iota_rec_at"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (RecEtaTele.iotaRecAtC (KView.withEnv W) K n).args x s ∧
        (RecEtaTele.iotaRecAtC (KView.withEnv W) K n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return** through the frame (the four saved words, the cell of `d` and the two slots `S1`, `S2`, each
a region or a written cell, given back to the stack area). -/
theorem ira_ret {n : Nat} {x : KArgs (KView.withEnv W) HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) {S1 S2 : SepProp}
    (hS1 : S1 ⊢ memRegion (s.regs.rsp.toBitVec - 56#64) 8) (hS2 : S2 ⊢ memRegion (s.regs.rsp.toBitVec - 48#64) 8)
    (hsp : s.regs.rsp = t.regs.rsp) (h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : iotaRecAtHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.i x.σ = .ok (v, σ') ∧ resOH v σ' st.noMem ∧
      KRep (KView.withEnv W) x.fe x' σ' ∧ KGeom (KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (KView.withEnv W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 56#64).toNat - x.lo.toNat) ∗ S1 ∗ S2 ∗
      ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (RecEtaTele.iotaRecAtC (KView.withEnv W) K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, frame7 h56]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono hS1 (sepConj_mono hS2 (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_iota_rec_at k) (n : Nat)
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hir : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((RecEtaTele.iotaRecAtC (KView.withEnv W) K n).Outcome 0 x R ra t) .entry := by
  have hb1 : XInfixAt b1 (k + b0.length) :=
    X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left hk))
  have hb3 : XInfixAt b3 (k + ((b0 ++ b1) ++ b2).length) := X86WP.infix_append_right hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    have h64 : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    rw [frame7 h56]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
      have := harea.below (n := 64) h64
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hal' : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    have hi32 : x.a.i < 2 ^ 32 := hlive.lt32 hrep.1.wf
    have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xrun hk
    refine wpS_callSpineLen (KView.withEnv W) (F := ?fr1) (by xtgt) hsl x x.x x.σ x.φ emp x.a.i ?mem1 h14 h15 hdi
      hlive hrep hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia) hal' hdf ?ret1
    case mem1 =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14]
      xent
    case ret1 =>
    intro s1 ⟨na, h1, hna, hfn, hax1, hdx1, hl1⟩
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hl1
    obtain ⟨htag1, hfl1, hh1, hw2, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv1
    have hax1' : s1.regs.rax.toBitVec.toNat = na := hax1
    have hdx1' : s1.regs.rdx.toBitVec.toNat = h1 := hdx1
    have hhl : h1 < x.x.img.us.length := by lia
    have hbr1 : s1.regs.rdx.toBitVec.toNat < x.x.img.us.length := by lia
    have hBR : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hBR (fun hU => ?_)
    obtain ⟨rd2, ra2⟩ := hU.unit s1.regs.rdx.toBitVec 8 2 rfl (by lia)
    obtain ⟨rd1, ra1⟩ := hU.tag s1.regs.rdx.toBitVec hbr1
    xrun hk
    all_goals clear rd1 ra1 rd2 ra2 hU
    rotate_left
    ·
      rename_i hb _
      rw [hdx1'] at hb
      have hnc : ∀ c us, v1 ≠ .const c us := by
        rintro c us rfl
        apply absurd hb
        simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte]; exact htag1
      xend
      refine ira_ret W K none x.σ x.x x.φ (S1 := memRegion (s.regs.rsp.toBitVec - 56#64) 8)
        (S2 := memRegion (s.regs.rsp.toBitVec - 48#64) 8) (fun _ h => h) (fun _ h => h) hsp h56 rfl rfl hsaved hkept
        ⟨run_notconst hfn hv1 hnc, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
    rename_i hb
    rw [hdx1'] at hb
    obtain ⟨c, us, rfl⟩ : ∃ c us, v1 = .const c us := by
      have := congrArg BitVec.toNat hb
      rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte] at this
      have h4 : tagOf (.e v1) = 4 := htag1.symm.trans this
      cases v1 <;> simp [tagOf] at h4 ⊢
    obtain ⟨⟨vc, hvc⟩, hc32, hu32, l, hl, hul, hlw, hl32⟩ := const_facts hrep.1 hv1
    have hpk : u64At x.x.img.us (h1 + 2) = pack c us := hfl1
    have hcu := const_units hpk hc32 hu32
    have hcs : h1 + 4 ≤ x.x.img.us.length := const_span hrep.1 hv1
    have hbr2 : s1.regs.rdx.toBitVec.toNat + 2 < x.x.img.us.length := by lia
    have hbr3 : s1.regs.rdx.toBitVec.toNat + 3 < x.x.img.us.length := by lia
    have hrc : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c := by
      rw [hdx1', hcu.1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hc32
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hf x x.x x.σ x.φ emp c ?mem2 h14 h15 hrc ⟨vc, hvc⟩ hrep hφ64
      hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia) hal' rfl ?ret2 ?end2
    case mem2 =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent
    case end2 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_drop hm' (by xent))))
    case ret2 =>
    intro s2 φ2 hφ2 hfa2 _ _ _ _
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    unfold FindAns at hfa2
    have hEA : EnvAcc x.x.env := hacc.2.2.1
    have hER : ConLecheX86.F2.Prove.Env.EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
    cases hfv : x.fe.findV x.σ.store c with
    | none =>
      simp only [hfv] at hfa2
      have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
      xstep 2
      rotate_left 1
      · rename_i h0; rw [hax2] at h0; exact absurd h0 (by decide)
      xrun hk
      xend
      refine ira_ret W K none x.σ x.x φ2 (S1 := memRegion (s.regs.rsp.toBitVec - 56#64) 8)
        (S2 := memRegion (s.regs.rsp.toBitVec - 48#64) 8) (fun _ h => h) (fun _ h => h) hsp h56 rfl rfl hsaved hkept
        ⟨run_norec hfn hv1 (fun cv mI rP isK rules h => by rw [hfv] at h; cases h), rfl, hrep,
          KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
    | some ci =>
      simp only [hfv] at hfa2
      obtain ⟨ws, lim, o, Oth, hraxN, hcr, hlim', hbg, hb0, hwb, hEC⟩ :=
        crec_gen s.regs.r14.toBitVec hfa2 hER hEA
      have hraxN' : s2.regs.rax.toBitVec.toNat = s2.regs.rdx.toBitVec.toNat + 8 * o := hraxN
      have hb0' : 0 < s2.regs.rdx.toBitVec.toNat := hb0
      have hbg' : s2.regs.rdx.toBitVec.toNat + 8 * ws.length ≤ 2 ^ 64 := hbg
      have hrb : RdOK s2.regs.rdx.toBitVec (8 * ws.length) := RdOK.of_wr hwb
      have hEC' : EnvCells s.regs.r14.toBitVec x.x.env = (s2.regs.rdx.toBitVec ↦₆₄* ws) ∗ Oth := hEC
      have hEC14 : EnvCells x.S x.x.env = (s2.regs.rdx.toBitVec ↦₆₄* ws) ∗ Oth := by
        rw [← h14]; exact hEC'
      have ho6 := hcr.1
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
        EnvCells s.regs.r14.toBitVec x.x.env from rfl, hEC']
      have hidx0 : (s2.regs.rax.toBitVec - s2.regs.rdx.toBitVec).toNat / 8 = o := by
        have h1 := s2.regs.rdx.toBitVec.isLt
        have h2 := s2.regs.rax.toBitVec.isLt
        simp only [BitVec.toNat_sub]
        lia
      have hidx3 : (s2.regs.rax.toBitVec + 24#64 - s2.regs.rdx.toBitVec).toNat / 8 = o + 3 := by
        have h1 := s2.regs.rdx.toBitVec.isLt
        have h2 := s2.regs.rax.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      xstep 6
      rotate_right 1
      refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s2.regs.rax.toBitVec + 12#64) (X86WP.Heap.MemRd.of_words64_in_at (a := s2.regs.rdx.toBitVec) (ws := ws) (by xent) rfl
        (by simp only [Width.bytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)) (fun rd12 => ?_)
      have ra12 : RdOK (s2.regs.rax.toBitVec + 12#64) 4 := ConLecheX86.F2.Store.Given.wd_acc hrb (c := 8 * (o + 1) + 4)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
      refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := s2.regs.rax.toBitVec + 24#64) (v := BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 24#64 - s2.regs.rdx.toBitVec).toNat / 8) 0#64))
        (by rw [hidx3]; exact ConLecheX86.F2.Store.Given.wd_lo (a := s2.regs.rdx.toBitVec) (ws := ws) (by xent)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)) (fun rd24 => ?_)
      have ra24 : RdOK (s2.regs.rax.toBitVec + 24#64) 4 := ConLecheX86.F2.Store.Given.wd_acc hrb (c := 8 * (o + 3))
        (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
      xstep 5
      all_goals try clear rd12 ra12 rd24 ra24
      rotate_left 1
      ·
        have hb6 : BitVec.setWidth 8
            (ws.getD ((s2.regs.rax.toBitVec - s2.regs.rdx.toBitVec).toNat / 8) 0#64) = 6#8 := by assumption
        rw [hidx0] at hb6
        obtain ⟨cv, mI, rP, isK, rules, rfl, hmI⟩ := rec_of hcr hb6
        have hfr : x.fe.findV x.σ.store c = some (.recInfo cv mI rP isK rules) := hfv
        have hmI' : (ws.getD (o + 3) 0#64).toNat % 2 ^ 32 = mI := by rw [← hmI]; simp [Store.fld]
        have hmIlt : mI < 2 ^ 32 := by rw [← hmI]; exact fld_lt _ 0 32
        have hnai : na ≤ x.a.i := numArgs_le _ hna
        have heq1 : na = mI + 1 := by
          have h : s1.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32
            (ws.getD ((s2.regs.rax.toBitVec + 24#64 - s2.regs.rdx.toBitVec).toNat / 8) 0#64)) + 1#64 := by
            assumption
          rw [hidx3] at h
          have h2 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
          lia
        have hlps : u32At ws (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0 = cv.lps.length := hcr.2.2.1.2.1
        have hlpsb : Store.fld (ws.getD (o + 1) 0#64) 32 32 + listWords cv.lps.length ≤ lim := hcr.2.2.1.1
        have hp32 : Store.fld (ws.getD (o + 1) 0#64) 32 32 < 2 ^ 32 := fld_lt _ 32 32
        have hplt : Store.fld (ws.getD (o + 1) 0#64) 32 32 < ws.length := by
          unfold listWords at hlpsb; lia
        have hn12 : (s2.regs.rax.toBitVec + 12#64 - s2.regs.rdx.toBitVec).toNat = 8 * (o + 1) + 4 := by
          have h1 := s2.regs.rdx.toBitVec.isLt
          have h2 := s2.regs.rax.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
        have hrcx : BitVec.setWidth 64 (BitVec.setWidth 32
            (ws.getD ((s2.regs.rax.toBitVec + 12#64 - s2.regs.rdx.toBitVec).toNat / 8) 0#64 >>>
              (8 * ((s2.regs.rax.toBitVec + 12#64 - s2.regs.rdx.toBitVec).toNat % 8))))
            = BitVec.ofNat 64 (Store.fld (ws.getD (o + 1) 0#64) 32 32) := by
          apply BitVec.eq_of_toNat_eq
          rw [hi32_at' ws hn12, BitVec.toNat_ofNat]
          exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hp32
            (Nat.pow_le_pow_right (by lia) (by lia)))).symm
        have hus : BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) =
            BitVec.ofNat 64 us := by
          rw [hdx1', hcu.2]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
        rw [hrcx]
        xnorm
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hBR (fun hU' => ?_)
        obtain ⟨rd3, ra3⟩ := hU'.unit s1.regs.rdx.toBitVec 12 3 rfl (by rw [hdx1']; lia)
        refine ConLecheX86.F2.Store.Given.wpS_rec0 .W32 (s2.regs.rdx.toBitVec) (BitVec.ofNat 64 (Store.fld (ws.getD (o + 1) 0#64) 32 32)) (ws) (v := BitVec.setWidth 32 (ws.getD (BitVec.toNat (BitVec.ofNat 64 (Store.fld (ws.getD (o + 1) 0#64) 32 32) * 8#64) / 8) 0#64)) (by xent) hrb hbg' (by rw [BitVec.toNat_ofNat]; lia) (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; congr 2; lia) (fun rd4 ra4 => ?_)
        xstep 2
        clear rd3 ra3 rd4 ra4 hU'
        have hus64 : us < 2 ^ 64 :=
          Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by lia) (by lia))
        have husN : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us := by
          rw [hus, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hus64
        have hlw64 : u64At x.x.img.us (us + 2) = BitVec.ofNat 64 l.length := hlw
        have hnus : x.σ.store.lsLen? us = some l.length := lsLen_of hl
        have hcvl : cv.lps.length < 2 ^ 32 := by
          rw [← hlps]; unfold u32At; exact fld_lt _ 0 32
        have hpidx : BitVec.toNat (BitVec.ofNat 64 (Store.fld (ws.getD (o + 1) 0#64) 32 32) * 8#64) / 8
            = Store.fld (ws.getD (o + 1) 0#64) 32 32 :=
          ConLecheX86.Prove.F5.Spine.idx0 (toNat_lit (Nat.lt_of_lt_of_le hp32
            (Nat.pow_le_pow_right (by lia) (by lia)))) hp32
        have hu32W : x.x.img.us.getD (us + 2) 0#32 = BitVec.ofNat 32 l.length := u64_lo_count hlw64 hl32
        have hB15 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
          rw [h15]; exact hacc.1.2.1
        have hrdok : RdOK (s.regs.r15.toBitVec +
            BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64) 4 :=
          rdok_lo32_at hB15 husN hu32 hul
        refine wpS_rd' (rd_lo32_at (B := s.regs.r15.toBitVec) (us := x.x.img.us) (a := us)
          (by xent) husN hu32 hul) (fun hrd => ?_)
        rw [hu32W] at hrd
        xnorm_at hrd
        xnorm_at hrdok
        xrun hk stops ["iota_rec_at__room"]
        case ht =>
          xend
          first
            | exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
                hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept (end_any' hm (by xent))
            | exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
                hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept (any_absorb (any_frame hm))
            | exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
                hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept (any_drop hm (by xent))
            | exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
                hsaved.2.2.2.2.2 (by first | exact hdf | rfl) hkept (any_absorb (any_absorb (any_frame hm)))
        all_goals
          first
            |
              (rename_i hcmp _
               rw [hpidx] at hcmp
               have hne2 : l.length ≠ cv.lps.length := by
                 intro he
                 apply beq_eq_false_iff_ne.mp hcmp
                 apply BitVec.eq_of_toNat_eq
                 rw [lvl_lo32, hlps, ← he, BitVec.toNat_ofNat]
                 exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl32
                   (Nat.pow_le_pow_right (by lia) (by lia)))).symm
               xend
               refine ira_ret W K none x.σ x.x φ2
                 (S1 := (s.regs.rsp.toBitVec - 56#64) ↦₆₄ s2.regs.rax.toBitVec)
                 (S2 := (s.regs.rsp.toBitVec - 48#64) ↦₆₄ s2.regs.rdx.toBitVec)
                 (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hsp h56 rfl rfl hsaved hkept
                 ⟨run_ne hfn hv1 hfr hna hnus (fun h => hne2 h.2), rfl, hrep, KGeom.refl _,
                   Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ ?_
               rw [h14, h15] at hm
               simp only [KCells, StoreCells2]
               rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC14]
               xsep hm
               done)
            |
              (refine X86WP.Loop.exit_goto_at hb1 (X86WP.Loop.label_head hb1 rfl)
                 (X86WP.Loop.fall_key _ _) ?_
               have husW : x.x.img.us.getD (h1 + 3) 0#32 = BitVec.ofNat 32 us := hcu.2
               rename_i hcmp _ hroom
               have hroomN : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by
                 simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hroom
                 exact hroom
               rw [hpidx] at hcmp
               have heq2 : l.length = cv.lps.length := by
                 have h' := congrArg BitVec.toNat hcmp
                 rw [lvl_lo32, hlps, BitVec.toNat_ofNat,
                   Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl32
                     (Nat.pow_le_pow_right (by lia) (by lia)))] at h'
                 exact h'.symm
               have hEOK : ConLecheX86.F2.Prove.F7.EnvOKW x.fe x.σ.store x.x.img x.x.env := hrep.2.2.1
               refine Tail.ira_room W K (hk := hk) (hir := hir) (hsf := hsf) (y := x) (t := t) (s := _)
                 (xg := x.x) (σ := x.σ) (φ := φ2) (A := _)
                 (Fr := ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
                   ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
                   ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
                   ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
                   (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
                 (bp := s.regs.rsp.toBitVec - 56#64) (Rv := s2.regs.rax.toBitVec)
                 (basev := s2.regs.rdx.toBitVec) (dv := s.regs.rsi.toBitVec)
                 (ex := x.a.i) (na := na) (hi := h1)
                 (cv := cv) (mI := mI) (rP := rP) (isK := isK) (rules := rules) (cn := c) (us := us)
                 (hrsp := ?_) (hbp := ?_)
                 (hrcx := by
                   have hb := WhnfCore.bufSz_bv (k := na) (by lia) hax1'
                   rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at hb)
                 (hrax := sub_toNat hroomN)
                 (hlimbp := hroomN) (hrbx := sw32_toNat hdi hi32)
                 (hex32 := hi32) (hr12 := ?_) (hr13 := ?_) (h14 := ?_) (h15 := ?_) (hdf := ?_)
                 (hkept := ?_) (ht14 := hsaved.2.2.2.2.1) (ht15 := hsaved.2.2.2.2.2)
                 (hal := hal') (harea := harea.below h56)
                 (hlo := hlim)
                 (hfacc := by
                   refine RdOK.within hsr ?_
                   have h : (s.regs.rsp.toBitVec - 56#64 - (s.regs.rsp.toBitVec - 56#64)).toNat = 0 := by
                     ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                   rw [h]
                   lia)
                 (hna32 := Nat.lt_of_le_of_lt (numArgs_le x.a.i hna) hi32)
                 (hex := ?_) (hargs := hna) (hmI1 := by lia)
                 (hcn := (findV_name hEOK.rep ⟨vc, hvc⟩ hfr).symm)
                 (hty := hEOK.types.find hfr) (hctor := hEOK.names.find hfr)
                 (hname := (hEOK.lives.find hfr).1) (hfire := (hEOK.lives.find hfr).2.2)
                 (hlps := hnus.trans (by rw [heq2])) (hus32 := hu32) (hcrec := hfa2) (hus := husW)
                 (hi32 := hh32) (hiw := ?_) (hdv := hsi) (hd64 := ?_) (hrep := hrep) (hacc := hacc)
                 (hφ := by lia) (htop := by unfold fuelTop at hφt ⊢; lia)
                 (hext := Store.Ext.refl _)
                 (hent := by
                   rw [show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 from by
                       ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                     show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 from by
                       ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                   rw [h14, h15]
                   simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                   rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl,
                     hEC14]
                   first
                     | xent
                     | (xnormt
                        xent))
                 (hexh := fun st h14' h15' hdf' hkept' hm' => by
                   first
                     | exact Runs.done (Or.inl (rmC.out_end _
                         ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf' hkept'
                         (any_drop hm' (by xent))))
                     | exact Runs.done (Or.inl (rmC.out_end _
                         ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf' hkept'
                         (any_absorb hm')))
                     | (refine Runs.done (Or.inl ?_)
                        refine rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf'
                          hkept' ?_
                        first
                          | exact any_drop hm' (by xent)
                          | exact any_absorb hm'))
                 (hgive := fun t' a' st hg h14' h15' hk' hm' => by
                   first
                     | exact Runs.done (Or.inl (rmC.out_end_of _ hg h14' h15' hk'
                         (any_drop hm' (by xent))))
                     | exact Runs.done (Or.inl (rmC.out_end_of _ hg h14' h15' hk' (any_absorb hm')))
                     | (refine Runs.done (Or.inl ?_)
                        refine rmC.out_end_of _ hg h14' h15' hk' ?_
                        first
                          | exact any_drop hm' (by xent)
                          | exact any_absorb hm'))
                 (hret := fun st v σ' x' φ' vs hmodel hargsA hresO hrep' hgeom hext' hφ' hext'_pk hrsp' hbp'
                     hdf' hkept' h14' h15' hm' hbound => by
                   have hvslen : vs.length = na := by
                     have h := (args_facts hrep.1.wf x.a.i hargsA hna).1
                     simpa only [IotaB.hs, List.length_map, List.length_nil, Nat.zero_add] using h
                   have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right
                     (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                       (buf_back hvslen hbound)))))) hm'
                   have hrun : iotaRecAtHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.i x.σ = .ok (v, σ') := by
                     rw [run_go hfn hv1 hfr hna (hnus.trans (by rw [heq2])) heq1 hargsA]
                     exact hmodel
                   refine X86WP.Loop.region_enter_at (b := b3) hb3 (X86WP.Loop.label_head hb3 rfl)
                     (X86WP.Loop.fall_key _ _) (M := SepProp.Satisfies _) hm2 ?_
                   refine Ret.ira_ret_blk (t := t) (u := s) (ra := ra)
                     (bp := s.regs.rsp.toBitVec - 56#64) (r := s.regs.rsp.toBitVec)
                     hbp' rfl hdf' hkept' h14' h15' hsaved (by first | exact hsr | exact hsr.1)
                     (by
                       rw [show s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 from by
                           ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                         show s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 from by
                           ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                         show s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 from by
                           ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                         show s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 from by
                           ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                         show s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                       xent)
                     ?_
                   intro st' hrsp'' hraxEq hdf'' hsaved'' hkept'' hmm
                   refine Runs.done (Or.inl ?_)
                   refine ira_ret W K v σ' x' φ'
                     (S1 := (s.regs.rsp.toBitVec - 56#64) ↦₆₄ s2.regs.rax.toBitVec)
                     (S2 := (s.regs.rsp.toBitVec - 48#64) ↦₆₄ s2.regs.rdx.toBitVec)
                     (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hsp h56 hrsp'' hdf''
                     hsaved'' hkept''
                     ⟨hrun, resOH_of_rax hresO hraxEq, hrep', hgeom, hext', Nat.le_trans hφ' hφ2, hext'_pk⟩ ?_
                   simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hmm
                   rw [show s.regs.rsp.toBitVec - 56#64 + 8#64 = s.regs.rsp.toBitVec - 48#64 from by
                       ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                     show s.regs.rsp.toBitVec - 56#64 + 16#64 = s.regs.rsp.toBitVec - 40#64 from by
                       ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hmm
                   xsep hmm)
               all_goals
                 first
                   | rfl
                   | assumption
                   | lia
                   | (simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
                      xent))
      ·
        exfalso
        have hz : s2.regs.rax.toBitVec = 0#64 := by
          first
            | assumption
            | exact eq_of_beq (by assumption)
        rw [hz] at hraxN'
        simp only [BitVec.toNat_ofNat] at hraxN'
        lia
      ·
        xrun hk
        have hb6 : (BitVec.setWidth 8 (ws.getD o 0#64) == 6#8) = false := by
          have h : (BitVec.setWidth 8
              (ws.getD ((s2.regs.rax.toBitVec - s2.regs.rdx.toBitVec).toNat / 8) 0#64) == 6#8) = false := by
            first
              | assumption
              | exact beq_eq_false_iff_ne.mpr (by assumption)
          rwa [hidx0] at h
        have hnr : ∀ cv mI rP isK rules, x.fe.findV x.σ.store c ≠ some (.recInfo cv mI rP isK rules) := by
          intro cv mI rP isK rules h
          rw [hfv] at h
          exact not_rec_of hcr hb6 cv mI rP isK rules (Option.some.inj h)
        xend
        refine ira_ret W K none x.σ x.x φ2 (S1 := memRegion (s.regs.rsp.toBitVec - 56#64) 8)
          (S2 := memRegion (s.regs.rsp.toBitVec - 48#64) 8) (fun _ h => h) (fun _ h => h) hsp h56 rfl rfl
          hsaved hkept ⟨run_norec hfn hv1 hnr, rfl, hrep, KGeom.refl _, Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ ?_
        rw [h14, h15] at hm
        simp only [KCells, StoreCells2]
        rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC14]
        all_goals xsep hm
      ·
        xrun hk
        have hb6' : BitVec.setWidth 8
            (ws.getD ((s2.regs.rax.toBitVec - s2.regs.rdx.toBitVec).toNat / 8) 0#64) = 6#8 := by assumption
        rw [hidx0] at hb6'
        obtain ⟨cv, mI, rP, isK, rules, rfl, hmI⟩ := rec_of hcr hb6'
        have hfr : x.fe.findV x.σ.store c = some (.recInfo cv mI rP isK rules) := hfv
        have hne1 : na ≠ mI + 1 := by
          have h : s1.regs.rax.toBitVec ≠ BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD ((s2.regs.rax.toBitVec + 24#64 - s2.regs.rdx.toBitVec).toNat / 8) 0#64)) + 1#64 := by
            first
              | assumption
              | exact beq_eq_false_iff_ne.mp (by assumption)
          rw [hidx3] at h
          intro hEq
          apply h
          apply BitVec.eq_of_toNat_eq
          have hmI' : (ws.getD (o + 3) 0#64).toNat % 2 ^ 32 = mI := by
            rw [← hmI]; simp [Store.fld]
          have hlt : mI < 2 ^ 32 := by rw [← hmI]; exact fld_lt _ 0 32
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        xend
        refine ira_ret W K none x.σ x.x φ2
          (S1 := (s.regs.rsp.toBitVec - 56#64) ↦₆₄ s2.regs.rax.toBitVec)
          (S2 := (s.regs.rsp.toBitVec - 48#64) ↦₆₄ s2.regs.rdx.toBitVec)
          (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) hsp h56 rfl rfl
          hsaved hkept ⟨run_ne hfn hv1 hfr hna (lsLen_of hl) (fun h => hne1 h.1), rfl, hrep, KGeom.refl _,
            Store.Ext.refl _, hφ2, fun _ _ _ => rfl⟩ ?_
        rw [h14, h15] at hm
        simp only [KCells, StoreCells2]
        rw [show (KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hEC14]
        xsep hm

end Region

section Meets

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem iotaRecAt_meets_code {k : Nat} (hk : XInfixAt code_iota_rec_at k) (n : Nat)
    (hf : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hir : (iotaRecC W K n).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len")) :
    (RecEtaTele.iotaRecAtC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_rec_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [RecEtaTele.iotaRecAtC, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
    BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts W K n x R ra t).runs_label
    (fun | .entry => r_entry W K hk n hf hir hsf hsl x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Meets

end ConLecheX86.F2.Prove.F7.Ira.Proof
