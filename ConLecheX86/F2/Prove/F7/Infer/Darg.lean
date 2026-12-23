import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Darg
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The model -/

theorem viewE_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  show (match σ.store.viewE? h with | some v => (pure v : RM NodeE) | none => throw Stop.exhausted) σ = _
  rw [hv]; rfl

theorem ie_not_app {fe : EnvV} {σ : RState} {a : Handle} {v : NodeE} (hv : σ.store.viewE? a = some v)
    (hn : ∀ f x, v ≠ .app f x) : isEagerReduceH fe a σ = .ok (false, σ) := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem ie_app_not_app {fe : EnvV} {σ : RState} {a f x : Handle} {v : NodeE}
    (ha : σ.store.viewE? a = some (.app f x)) (hv : σ.store.viewE? f = some v)
    (hn : ∀ g y, v ≠ .app g y) : isEagerReduceH fe a σ = .ok (false, σ) := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run ha)]
  show (viewE f >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem ie_app_app_not_const {fe : EnvV} {σ : RState} {a f x g y : Handle} {v : NodeE}
    (ha : σ.store.viewE? a = some (.app f x)) (hf : σ.store.viewE? f = some (.app g y))
    (hv : σ.store.viewE? g = some v) (hn : ∀ c us, v ≠ .const c us) :
    isEagerReduceH fe a σ = .ok (false, σ) := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run ha)]
  show (viewE f >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hf)]
  show (viewE g >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem ie_const {fe : EnvV} {σ : RState} {a f x g y c us : Handle}
    (ha : σ.store.viewE? a = some (.app f x)) (hf : σ.store.viewE? f = some (.app g y))
    (hg : σ.store.viewE? g = some (.const c us)) :
    isEagerReduceH fe a σ = .ok (c == fe.wk.get .eagerReduceName, σ) := by
  show (viewE a >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run ha)]
  show (viewE f >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hf)]
  show (viewE g >>= fun r => _) σ = _
  rw [RM.bind_ok (viewE_run hg)]
  rfl

/-- `defeqArgH` on the eager test's answer `b`: the eager slot when `true`, the plain slot when `false`. -/
theorem defeqArg_run {k : KnotH} {fe : EnvV} {σ : RState} {d a ta ty : Handle} {b : Bool}
    (hb : isEagerReduceH fe a σ = .ok (b, σ)) :
    defeqArgH k fe d a ta ty σ = (if b then k.defeqE d ta ty else k.defeq d ta ty) σ := by
  show (isEagerReduceH fe a >>= fun r => _) σ = _
  rw [RM.bind_ok hb]

/-- A child of a live node of a well-formed store is live. -/
theorem live_app_fn {st : Store} (hwf : st.WF2) {a f x : Handle} (ha : st.viewE? a = some (.app f x)) :
    LiveE st f := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF ha
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF ha] at hs
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨F, X, hF, -, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hc
  obtain ⟨v, hv⟩ := live_of_decodeE (by rw [hF]; rfl)
  show (st.viewE? f).isSome
  show (match st.node? f with | some (.e v) => some v | _ => none).isSome
  rw [hv]; rfl

/-! ## A tail jump in the knot form -/

section Tail

variable [XHost] (V : KView)

def reArg {α α' : Type} (a : KArgs V α) (b : α') : KArgs V α' :=
  ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, b⟩

/-- **A tail jump from a function in the knot form** (`rmC V sig m n`, entered at `t` with the ghost `a`) to one
that meets `rmC V sig' m' n'` at `f`, at the same ghost but for the arguments (`reArg V a b`): the jump state `s` has
the entry's `rsp`, callee-saved registers, `Kept` and DF; its memory is the callee's pre-state beside the return
cell and the caller's frame; the callee's model run from the state is the caller's (`hm`), neither has argument buffers, the
return registers are the caller's. Then the jump is an exit of the region that reaches the caller's outcome. -/
theorem tail_exit {α α' β : Type} {sig : KSig α β} {sig' : KSig α' β}
    {m : α → EnvV → Bool → RM β} {m' : α' → EnvV → Bool → RM β} {n n' : Nat} {f : Int64}
    (hc : (rmC V sig' m' n').Meets 0 f) (a : KArgs V α) (b : α') {R : SepProp} {ra : Int64}
    {t s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (rmC V sig m n).Outcome 0 a R ra t st → T st)
    (hM : ∀ mm, M mm → mm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (rmC V sig' m' n').args (reArg V a b) s.noMem)
    (hacc : (rmC V sig' m' n').acc (reArg V a b) s.noMem)
    (hm : m' b a.fe a.e a.σ = m a.a a.fe a.e a.σ)
    (hx0 : sig'.xcells b = emp) (hx1 : sig.xcells a.a = emp) (hres : sig'.res = sig.res) :
    ExitS (fun a s' => Runs a s' T) f s M := by
  intro mm hmm
  have hmem := hM mm hmm
  show Eventually (step1C Host.exe) T ⟨{ s with dmem := mm }, f⟩
  refine Contract.Meets.use hc (x := reArg V a b) (R := R) (ra := ra) (t := { s with dmem := mm }) ?_ hargs hacc
    ?_ ?_
  · refine ⟨hal, hdf, ?_⟩
    have h2 := sat_split_retCell hmem
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 h => ?_) h2
    refine sat_split_region (n := 0) (by decide) ?_
    rw [memRegion_zero, emp_sepConj]
    show m2 ⊨ (KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ sig'.xcells b ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R
    rw [hx0, emp_sepConj]
    exact h
  · have harea := hacc.2.2
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)
  · intro st ho
    refine Eventually.done _ (hT st ?_)
    have hpost : (rmC V sig' m' n').post (reArg V a b) ({ s with dmem := mm } : MachineData).noMem st.data.noMem =
        (rmC V sig m n).post a t.noMem st.data.noMem := by
      simp only [rmC, reArg]
      rw [hm, hx0, hx1, hres, hrsp]
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem'⟩, hk, -⟩ | ⟨he, hany⟩
    · refine Or.inl ⟨hpc, ⟨?_, h2, ?_, ?_⟩, Exit.kept_trans hkept hk, trivial⟩
      · rw [h1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp]; rfl
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h3
        obtain ⟨c12, c22, c23, c24, c25, c26⟩ := hsaved
        exact ⟨b1.trans c12, b2.trans c22, b3.trans c23, b4.trans c24, b5.trans c25, b6.trans c26⟩
      · rw [← hpost]
        have e : ({ s with dmem := mm } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec := by
          show s.regs.rsp.toBitVec = _; rw [hrsp]
        rw [← e]
        exact hmem'
    · exact Or.inr ⟨Exit.GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept, hany⟩

end Tail

/-! ## Facts of the store image -/

theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨ent, he, -⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have hs := hok.wf2.span h ent he
  have hs1 : 2 ≤ (h : Nat) := hs.1
  have hs2 : (h : Nat) + ent.node.units ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := two_le_words ent.node; omega
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  rw [hok.arena.len]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The low byte of a live expression node's header unit is its tag. -/
theorem tag_fld {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : (us.getD h 0#32).toNat % 256 = tagOf (.e e) := by
  obtain ⟨ent, hn, he⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have ht := har.tag_byte hn
  rw [he] at ht
  exact ht

/-- The fields of a live node, in units. -/
theorem fields_of {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) : FieldsOK2 us h (.e e) := by
  obtain ⟨ent, hn, he⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have := (har.node h ent hn).2
  rw [he] at this; exact this

/-- The kids of a live application node: the function is live, both are below the node. -/
theorem app_kids {st : Store} (hwf : st.WF2) {a f y : Nat} (ha : st.viewE? a = some (.app f y)) :
    LiveE st f ∧ f < a ∧ y < a := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF ha)
  have hd : st.decodeE a = opt2 ConLeche.Expr.app (st.decodeE f) (st.decodeE y) :=
    ConLecheX86.Link.decodeE_of_view hwf.toWF ha
  rw [hA] at hd
  obtain ⟨F, Y, hF, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  obtain ⟨f', y', h1, h2, h3, -, -⟩ := ConLecheX86.Link.decodeE_app_inv hA
  rw [ha] at h1
  cases h1
  obtain ⟨v, hv⟩ := live_of_decodeE (by rw [hF]; rfl)
  refine ⟨?_, h2, h3⟩
  show (match st.node? f with | some (.e v) => some v | _ => none).isSome
  rw [hv]; rfl

/-- The kids of a live constant node lie below it. -/
theorem const_kids {st : Store} (hwf : st.WF2) {g c us : Nat} (hg : st.viewE? g = some (.const c us)) :
    c < g ∧ us < g := by
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hg)
  have hd : st.decodeE g = opt2 ConLeche.Expr.const (st.decodeN c) (st.decodeLs us) :=
    ConLecheX86.Link.decodeE_of_view hwf.toWF hg
  rw [hG] at hd
  obtain ⟨C, Us, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  obtain ⟨c', us', h1, h2, h3, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hG
  rw [hg] at h1
  cases h1
  exact ⟨h2, h3⟩

theorem app_of_tag {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f y, v = .app f y := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ c us, v = .const c us := by
  cases v <;> first | exact ⟨_, _, rfl⟩ | cases h

theorem not_app_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f y, v ≠ .app f y := by
  rintro f y rfl; exact h rfl

theorem not_const_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 4) : ∀ c us, v ≠ .const c us := by
  rintro c us rfl; exact h rfl

/-- A unit holding a handle below `2^32`, zero-extended into a 64-bit register (`movl c(%r15,%rdi,4), %e..`). -/
theorem lo32_unit {f : Nat} (hf : f < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 f) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The 4 bytes of H slot 45 (`BI_N_EAGER_REDUCE`, `8372(%r14)`) may be read. -/
theorem rd_h45 [XHost] {r : BitVec 64} {L : Nat} (hL : 46 ≤ L) (h : RdOK (r + 8192#64) (4 * L)) :
    RdOK (r + 8372#64) 4 := by
  have e : r + 8372#64 = r + 8192#64 + BitVec.ofNat 64 180 := by rw [BitVec.add_assoc]; rfl
  rw [e]
  exact h.sub 180 4 (by omega)

/-- The name compare `cmpl 8372(%r14), %eax` on a name handle `c` below `2^32`: equal words are equal handles. -/
theorem name_eq {c : Nat} {w : BitVec 32} (hc : c < 2 ^ 32) (h : BitVec.setWidth 32 (BitVec.ofNat 64 c) = w) :
    (c == w.toNat) = true := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at this
  simp only [beq_iff_eq]
  omega

theorem name_ne {c : Nat} {w : BitVec 32} (hc : c < 2 ^ 32)
    (h : (BitVec.setWidth 32 (BitVec.ofNat 64 c) == w) = false) : (c == w.toNat) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
  intro e
  apply h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- A byte compare of a header unit's low byte (`cmpb $c, 0(%r15,%rcx,4)`) that fails: the tag is not `c`. -/
theorem tag8_ne {w : BitVec 32} {t : Nat} {c : BitVec 8} (ht : w.toNat % 256 = t)
    (h : (BitVec.setWidth 8 w == c) = false) : t ≠ c.toNat := by
  intro e
  have e' : BitVec.setWidth 8 w = c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Nat.reducePow]
    omega
  rw [e'] at h
  simp at h

/-- A byte compare of a header unit's low byte that holds: the tag is `c`. -/
theorem tag8_eq {w : BitVec 32} {t : Nat} {c : BitVec 8} (ht : w.toNat % 256 = t)
    (h : BitVec.setWidth 8 w = c) : t = c.toNat := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.reducePow] at this
  omega

/-! ## The region -/

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The store's cells besides the arena. -/
def SRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

omit [XHost] in
theorem kcells_eq (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ SRest S x.img) ∗ (V.T.cells S x.tv ∗ (V.envCells S B x.env ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept))) := rfl

omit [XHost] in
theorem knotwords_eq (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ (((S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
      ((S + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat)) := rfl

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V DA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "infer_darg"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (dargC V K n).args x s ∧ (dargC V K n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- The region's memory (the cut's, with `KCells` and `KnotWords` unfolded and `r14`, `r15` for `S`, `B`). -/
def DMem (x : KArgs V DA) (R : SepProp) (ra : Int64) (r14 r15 rsp : BitVec 64) : SepProp :=
  (rsp ↦₆₄ ra.toBitVec) ∗ (((((X86WP.Heap.pointsToWords32 r15 x.x.img.us) ∗ SRest r14 x.x.img) ∗ (V.T.cells r14 x.x.tv ∗
    (V.envCells r14 r15 x.x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (r14 + 8192#64) x.x.hs ∗
      V.keptCells r14 r15 x.x.kept)))) ∗ ((((r14 + 56#64) ↦₆₄ x.lim) ∗ (((r14 + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((r14 + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat))) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat))) ∗ R)

/-- **The tail jump of `infer_darg`** to `defeq` or `defeq_e` (any contract of the `defeq` form at rank `n`): the
jump state `s'` has the entry's frame (`rsp`, callee-saved, `Kept`, DF) and `(rdi, rsi, rdx) = (ta, ty, d)`; the
callee's model run is `defeqArgH`'s on the state (`hm`). -/
theorem darg_jmp {n : Nat} {mf : HHD → EnvV → Bool → RM Bool} {f : Int64}
    (hc : (rmC V sigHHDB mf n).Meets 0 f) (x : KArgs V DA) {R : SepProp} {ra : Int64} {t s s' : MachineData}
    (hpre : (cuts V K n x R ra t).pre .entry s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs s s') (hkp : Kept s s')
    (hdf : s'.df = false)
    (hdi' : s'.regs.rdi.toBitVec.toNat = x.a.ta) (hsi' : s'.regs.rsi.toBitVec.toNat = x.a.ty)
    (hdx' : s'.regs.rdx.toBitVec.toNat = x.a.d)
    (hm : mf ⟨x.a.ta, x.a.ty, x.a.d⟩ x.fe x.e x.σ =
      defeqArgH (K x.fe n x.e) x.fe x.a.d x.a.a x.a.ta x.a.ty x.σ) :
    ExitS (fun a s' => Runs a s' ((cuts V K n x R ra t).Tgt ((dargC V K n).Outcome 0 x R ra t) 0)) f s'
      (SepProp.Satisfies (DMem V x R ra s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rsp.toBitVec)) := by
  obtain ⟨hsp, hsaved, -, hkept, hal, ⟨h14, h15, ⟨-, -, -, -, -, hlta, hlty⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
  obtain ⟨c12, c22, c23, c24, c25, c26⟩ := hsaved
  refine tail_exit V hc x ⟨x.a.ta, x.a.ty, x.a.d⟩ (fun st h => Or.inl h) ?_ (hrsp.trans hsp)
    ⟨b1.trans c12, b2.trans c22, b3.trans c23, b4.trans c24, b5.trans c25, b6.trans c26⟩ (Exit.kept_trans hkept hkp)
    hdf (by rw [hrsp]; exact hal) ?_ ?_ hm rfl rfl rfl
  · intro mm hmm
    rw [kcells_eq, knotwords_eq, ← h14, ← h15, hrsp]
    exact hmm
  · refine ⟨?_, ?_, ⟨hdi', hsi', hdx', hlta, hlty⟩, hrep, hφn, hφt, hlim, ?_⟩
    · show s'.regs.r14.toBitVec = x.S; rw [b5]; exact h14
    · show s'.regs.r15.toBitVec = x.B; rw [b6]; exact h15
    · show x.lo.toNat + 0 ≤ s'.regs.rsp.toBitVec.toNat; rw [hrsp]; have := harea.1; omega
  · refine ⟨hacc, trivial, ?_⟩
    show StackArea x.lo s'.regs.rsp.toBitVec; rw [hrsp]; exact harea

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferDarg.code k)
    (hH : ∀ fe x σ, KRep V fe x σ → InferH fe σ.store x.hs) (hL : ∀ fe x σ, KRep V fe x σ → 46 ≤ x.hs.length)
    (n : Nat) (hKM : KnotMeets V K n) (x : KArgs V DA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((dargC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hla, hlta, hlty⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  have hHx := hH _ _ _ hrep
  have hLx := hL _ _ _ hrep
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hBw : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
  obtain ⟨ha0, ha2, hwl, hal', ha32⟩ := live_facts hok hla
  have hH45 : RdOK (s.regs.r14.toBitVec + 8372#64) 4 := rd_h45 hLx hHr
  rw [kcells_eq, knotwords_eq, ← h14, ← h15]
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hla
  have htag := tag_fld hok.arena hva
  xstep 2
  rw [hcx]
  xstep 1
  ·
    rename_i hne
    have hn := not_app_of_tag (tag8_ne htag hne)
    exact darg_jmp V K hKM.defeq x hpre0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hdf hdi hsi hdx
      (by rw [defeqArg_run (ie_not_app hva hn)]; rfl)
  rename_i heq
  obtain ⟨f, y, rfl⟩ := app_of_tag (tag8_eq htag heq)
  obtain ⟨hlf, hfa, hya⟩ := app_kids hok.wf2 hva
  have hw1 : x.x.img.us.getD (x.a.a + 1) 0#32 = BitVec.ofNat 32 f := (fields_of hok.arena hva).1
  obtain ⟨hf0, hf2, -, hfl, hf32⟩ := live_facts hok hlf
  xstep 1
  rw [hcx, hw1, lo32_unit (f := f) (by omega)]
  have hidxf : (BitVec.ofNat 64 f).toNat = f := by
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.1 hlf
  have htagf := tag_fld hok.arena hvf
  xstep 1
  rw [hidxf]
  xstep 1
  ·
    rename_i hne
    have hn := not_app_of_tag (tag8_ne htagf hne)
    exact darg_jmp V K hKM.defeq x hpre0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hdf hdi hsi hdx
      (by rw [defeqArg_run (ie_app_not_app hva hvf hn)]; rfl)
  rename_i heqf
  obtain ⟨g, z, rfl⟩ := app_of_tag (tag8_eq htagf heqf)
  obtain ⟨hlg, hgf, hzf⟩ := app_kids hok.wf2 hvf
  have hw1f : x.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 g := (fields_of hok.arena hvf).1
  obtain ⟨hg0, hg2, -, hgl, hg32⟩ := live_facts hok hlg
  xstep 1
  rw [hidxf, hw1f, lo32_unit (f := g) (by omega)]
  have hidxg : (BitVec.ofNat 64 g).toNat = g := by
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.1 hlg
  have htagg := tag_fld hok.arena hvg
  xstep 1
  rw [hidxg]
  xstep 1
  ·
    rename_i hne
    have hn := not_const_of_tag (tag8_ne htagg hne)
    exact darg_jmp V K hKM.defeq x hpre0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hdf hdi hsi hdx
      (by rw [defeqArg_run (ie_app_app_not_const hva hvf hvg hn)]; rfl)
  rename_i heqg
  obtain ⟨c, us, rfl⟩ := const_of_tag (tag8_eq htagg heqg)
  obtain ⟨hcg, husg⟩ := const_kids hok.wf2 hvg
  have hw1g : x.x.img.us.getD (g + 2) 0#32 = BitVec.ofNat 32 c :=
    (u64At_pack (fields_of hok.arena hvg) (by omega) (by omega)).1
  xstep 1
  rw [hidxg, hw1g, lo32_unit (f := c) (by omega)]
  have hc32 : @LT.lt Nat _ c (2 ^ 32) := by omega
  have her : (x.x.hs.getD 45 0#32).toNat = x.fe.wk.get .eagerReduceName := hHx.eagerReduce
  xstep 2
  ·
    rename_i hne
    have hb := name_ne hc32 hne
    rw [her] at hb
    exact darg_jmp V K hKM.defeq x hpre0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hdf hdi hsi hdx
      (by rw [defeqArg_run (ie_const hva hvf hvg), hb]; rfl)
  ·
    rename_i heqn
    have hb := name_eq hc32 heqn
    rw [her] at hb
    xrun hk
    exact darg_jmp V K hKM.defeqE x hpre0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hdf hdi hsi hdx
      (by rw [defeqArg_run (ie_const hva hvf hvg), hb]; rfl)

end Region

/-! ## The theorem -/

/-- **`infer_darg` meets its contract** on every host that holds its code, at every
placement `k`, for every view `V` and knot `K`, when the knot's entries meet theirs at rank `n` (`KnotMeets`: its
`defeq` and `defeq_e`), the H area means what `InferH` says and holds slot 45 (`46 ≤ hs.length`): for every model
state the bytes stand for and live handles `ta`, `ty` in `rdi`, `rsi`, the depth `d` in `rdx` and the live argument `a` in
`rcx`, the call
returns `rax` = the value of `defeqArgH (K fe n eager) fe d a ta ty` with the new state's image in memory, or ends at a
give-up. -/
theorem darg_meets_code [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferDarg.code k) (V : KView)
    (K : EnvV → Nat → Bool → KnotH)
    (hH : ∀ fe x σ, KRep V fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep V fe x σ → 46 ≤ x.hs.length) (n : Nat) (hKM : KnotMeets V K n) :
    (dargC V K n).Meets 0 (Kraken.Labels.label! "infer_darg") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  have hm2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗
      KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  rw [emp_sepConj] at hm2
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk hH hL n hKM x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hm2

end ConLecheX86.F2.Prove.F7.Infer.Darg
