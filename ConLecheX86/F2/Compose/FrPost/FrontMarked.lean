import ConLecheX86.F2.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Compose.FrPost.FrMainCapJ5
import ConLecheX86.F2.M4a.FrontPacked

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.FrontMarked

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Parse
open ConLecheX86.Model.Builtin ConLecheX86.Link

/-! ## The invariant -/

/-- **Every bit is the maker's**: the bit of a node is `resOf` of the node, read in the store itself, and a handle
without a node has no bit. -/
structure Marked (st : Store) : Prop where
  bit : ∀ (h : Handle) (v : Node), st.node? h = some v → st.resBit h = st.resOf v
  node : ∀ h : Handle, st.resBit h = true → (st.node? h).isSome = true

/-- Every node lies below the top. -/
def Below (st : Store) : Prop := ∀ (h : Handle) (v : Node), st.node? h = some v → h < st.top

/-- The children of every node lie below the node. -/
def KidsLt (st : Store) : Prop := ∀ (h : Handle) (v : Node), st.node? h = some v → ∀ c ∈ v.kids, c < h

theorem below_of_wf {st : Store} (hwf : st.WF) : Below st := by
  intro h v hn
  unfold node? at hn
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.lt_top he

theorem kidsLt_of_wf {st : Store} (hwf : st.WF) : KidsLt st := fun _ _ hn => hwf.kids_lt hn

/-- The empty store has no node and no bit. -/
theorem marked_empty2 (cap : Nat) : Marked (Store.empty2 cap) where
  bit := fun h v hn => by simp [Store.empty2, node?] at hn
  node := fun h hb => by simp [Store.empty2, resBit] at hb

/-- `resOf` reads the bits of the children, the names' declarations and the literal flags, and nothing else. -/
theorem resOf_congr {st st' : Store} {v : Node} (hb : ∀ c ∈ v.kids, st'.resBit c = st.resBit c)
    (hd : st'.decl = st.decl) (hn : st'.natRes = st.natRes) (hs : st'.strRes = st.strRes) :
    st'.resOf v = st.resOf v := by
  have hD : ∀ n, st'.declOf n = st.declOf n := fun n => by unfold Store.declOf; rw [hd]
  rcases v with (w|w|us|w|x|x)
  · cases w <;> simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb <;>
      simp only [resOf, hD, hn, hs, hb]
  all_goals rfl

/-! ## One maker step -/

/-- The bits behind the makers' new node: `resOf` of the node at its place, the old bit everywhere else. -/
theorem addNode2_resBit (st : Store) (v : Node) (g : Handle) :
    (addNode2 st v).resBit g = if placeU st.top v = g then st.resOf v else st.resBit g := by
  unfold resBit
  by_cases hg : placeU st.top v = g
  · subst hg
    cases hr : st.resOf v <;> simp [addNode2, hr, Std.HashSet.contains_insert, Std.HashSet.contains_erase]
  · cases hr : st.resOf v <;> simp [addNode2, hr, hg, Std.HashSet.contains_insert, Std.HashSet.contains_erase]

/-- What a maker step leaves of `Below`, of the old nodes and, given the children's order behind it, of `Marked`. -/
structure Kept (st st' : Store) : Prop where
  below : Below st'
  old : ∀ (h : Handle) (v : Node), st.node? h = some v → st'.node? h = some v
  marked : KidsLt st' → Marked st → Marked st'

theorem kept_refl {st : Store} (hb : Below st) : Kept st st := ⟨hb, fun _ _ h => h, fun _ h => h⟩

/-- A new node at the top. -/
theorem kept_addNode2 {st : Store} (v : Node) (hb : Below st) : Kept st (addNode2 st v) := by
  have hpl := top_le_place st.top v
  have hup := Node.units_pos v
  have hold : ∀ (h : Handle) (w : Node), st.node? h = some w → placeU st.top v ≠ h := by
    intro h w hn
    have h1 := hb h w hn
    simp only [Handle] at *
    omega
  refine ⟨fun h w hn => ?_, fun h w hn => ?_, fun hk hm => ⟨fun h w hn => ?_, fun h hr => ?_⟩⟩
  · show h < placeU st.top v + v.units
    rw [addNode2_node?] at hn
    split at hn
    · rename_i hg; simp only [Handle] at *; omega
    · have h1 := hb h w hn; simp only [Handle] at *; omega
  · rw [addNode2_node?, ite_eq_right (hold h w hn)]; exact hn
  · have hkw := hk h w hn
    rw [addNode2_resBit]
    rw [addNode2_node?] at hn
    split at hn
    · rename_i hg
      cases hn
      rw [ite_eq_left hg]
      refine (resOf_congr (st := st) (st' := addNode2 st v) (fun c hc => ?_) rfl rfl rfl).symm
      have h1 := hkw c hc
      rw [addNode2_resBit, ite_eq_right (by simp only [Handle] at *; omega)]
    · rename_i hg
      rw [ite_eq_right hg, hm.bit h w hn]
      have h2 := hb h w hn
      refine (resOf_congr (st := st) (st' := addNode2 st v) (fun c hc => ?_) rfl rfl rfl).symm
      have h1 := hkw c hc
      rw [addNode2_resBit, ite_eq_right (by simp only [Handle] at *; omega)]
  · rw [addNode2_resBit] at hr
    rw [addNode2_node?]
    split at hr
    · rename_i hg; rw [ite_eq_left hg]; rfl
    · rename_i hg; rw [ite_eq_right hg]; exact hm.node h hr

/-- A list, a string or a large number found again: at most the top moves. -/
theorem kept_hitSt {st : Store} (v : Node) (hb : Below st) : Kept st (st.hitSt v) := by
  refine ⟨fun h w hn => ?_, fun _ _ hn => hn, fun _ hm => ⟨fun h w hn => ?_, fun h hr => hm.node h hr⟩⟩
  · have h1 := hb h w hn
    have h2 := (hitSt_ext st v).top
    simp only [Handle] at *
    omega
  · exact (hm.bit h w hn).trans (resOf_congr (fun _ _ => rfl) rfl rfl rfl).symm

theorem kept_intern2 {st st' : Store} {v : Node} {h : Handle} (hb : Below st)
    (hi : st.intern2 v = some (h, st')) : Kept st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact kept_refl hb
  · exact kept_addNode2 v hb

theorem kept_internC2 {st st' : Store} {v : Node} {h : Handle} (hb : Below st)
    (hi : st.internC2 v = some (h, st')) : Kept st st' := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact kept_refl hb
  · exact kept_hitSt v hb
  · exact kept_addNode2 v hb

/-! ## A chain of maker steps -/

/-- The children's order of a later store holds in an earlier one, whose nodes it still has. -/
theorem KidsLt.of_old {st st' : Store} (ho : ∀ (h : Handle) (v : Node), st.node? h = some v → st'.node? h = some v)
    (hk : KidsLt st') : KidsLt st := fun h v hn => hk h v (ho h v hn)

theorem kept_of_interns {a b : Store} (hab : InternsMkF2 a b) (hb : Below a) : Kept a b := by
  have step : ∀ {st st₁ st₂ : Store}, Kept st st₁ → Kept st₁ st₂ → Kept st st₂ := fun k1 k2 =>
    ⟨k2.below, fun h v hn => k2.old h v (k1.old h v hn),
      fun hk hm => k2.marked hk (k1.marked (KidsLt.of_old k2.old hk) hm)⟩
  induction hab with
  | refl => exact kept_refl hb
  | step hi _ ih => have k := kept_intern2 hb hi; exact step k (ih k.below)
  | stepC hi _ ih => have k := kept_internC2 hb hi; exact step k (ih k.below)

/-- **The makers keep the marks**: along a chain of maker steps from a store whose nodes lie below its top to a
well-formed store. -/
theorem marked_of_interns {a b : Store} (hab : InternsMkF2 a b) (hb : Below a) (hwf : b.WF) (hm : Marked a) :
    Marked b :=
  (kept_of_interns hab hb).marked (kidsLt_of_wf hwf) hm

/-! ## The table run -/

/-- **The table run keeps the marks**, for every word list and string table. -/
theorem runMarked {strs : List UInt8} {ws : List Nat} {r r' : BiSt} (hr : runStepsF2 strs ws r = some r')
    (hwf : r.st.WF) (hwf' : r'.st.WF) (hm : Marked r.st) : Marked r'.st :=
  marked_of_interns (runSteps_internsMkF2 hr) (below_of_wf hwf) hwf' hm

/-- **The pinned table run from the empty store**: the store is well formed, has grown, and its marks are the
makers'. -/
theorem runMarked_empty2 {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {r : BiSt}
    (hr : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some r) :
    r.st.WF ∧ ConLecheX86.Link.Kept.Grows (Store.empty2 cap) r.st ∧ Marked r.st := by
  have hwf0 := empty2_WF h1 h2
  have g := FrMainCapJ5.run_grows (st := Store.empty2 cap) rfl hwf0 hr
  exact ⟨g.1, g.2, runMarked hr hwf0 g.1 (marked_empty2 cap)⟩

/-! ## The reading -/

theorem foldApp_interns {room : Room} : ∀ {rs : List LineRec} {p p' : PState} {n : Nat},
    ConLecheX86.Link.Renum.foldApp (applyLineMF2 room) p rs n = .ok p' → InternsMkF2 p.st p'.st
  | [], p, p', n, h => by cases h; exact .refl _
  | r :: rs, p, p', n, h => by
    unfold ConLecheX86.Link.Renum.foldApp at h
    cases ha : applyLineMF2 room p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 =>
      rw [ha] at h
      exact (Parse.applyLineM_internsMkF2 ha).trans (foldApp_interns h)

/-- The reading of an input changes the store by maker steps only. -/
theorem inputM_interns {room : Room} {p p' : PState} {ls : List (List UInt8)}
    (h : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p ls p') : InternsMkF2 p.st p'.st := by
  obtain ⟨m', h⟩ := h
  obtain ⟨rs, -, h2⟩ := ConLecheX86.Prove.F1.RenumLines.streamR_records
    (ConLecheX86.F2.Prove.F1.RenumLines.applyLineM_appSucc room) h
  obtain ⟨rs', -, h3⟩ := ConLecheX86.Link.Renum.foldR_ok h2
  exact foldApp_interns h3

/-- The two starts and the two inputs change the store by maker steps only. -/
theorem frontInterns {room : Room} {stN : Store} {p0 p1 p2 p3 : PState} {ls1 ls2 : List (List UInt8)}
    (h0 : startMF2 stN = .ok p0)
    (h1 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p0 ls1 p1)
    (h2 : startMF2 p1.st = .ok p2)
    (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 ls2 p3) : InternsMkF2 stN p3.st :=
  ((Parse.startM_internsMkF2 h0).trans (inputM_interns h1)).trans
    ((Parse.startM_internsMkF2 h2).trans (inputM_interns h3))

/-- **The reading keeps the marks**, from the four equations of `Grows.frontGrows`. -/
theorem frontMarked {room : Room} {stN : Store} {p0 p1 p2 p3 : PState} {ls1 ls2 : List (List UInt8)}
    (hwf : stN.WF)
    (h0 : startMF2 stN = .ok p0)
    (h1 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p0 ls1 p1)
    (h2 : startMF2 p1.st = .ok p2)
    (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 ls2 p3)
    (hm : Marked stN) : Marked p3.st :=
  marked_of_interns (frontInterns h0 h1 h2 h3) (below_of_wf hwf)
    (ConLecheX86.F2.Compose.FrPost.Grows.frontGrows hwf h0 h1 h2 h3).1.wf hm

/-! ## The bit by kind, when nothing is declared -/

/-- **The bit of a node when no name is declared and no literal is resolved**, from the children's bits `b`: true for a
bound variable and a sort, the type's bit for a free variable, the children's bits together for an application, a
binder and a let, false for a constant, a literal, a projection and everything that is not an expression. -/
def freshBit (b : Handle → Bool) : Node → Bool
  | .e (.bvar _) | .e (.sort _) => true
  | .e (.fvar _ ty) => b ty
  | .e (.app f a) => b f && b a
  | .e (.lam ty x) | .e (.forallE ty x) => b ty && b x
  | .e (.letE ty v x) => b ty && b v && b x
  | .e (.const _ _) | .e (.natLit _) | .e (.strLit _) | .e (.proj _ _ _) => false
  | .l _ | .ls _ | .n _ | .s _ | .bs _ => false

theorem resOf_fresh {st : Store} (hd : ∀ n, st.declOf n = 0) (hn : st.natRes = false)
    (hs : st.strRes = (false, false)) (v : Node) : st.resOf v = freshBit st.resBit v := by
  rcases v with (w|w|us|w|x|x)
  · cases w <;> simp [resOf, freshBit, hd, hn, hs]
  all_goals rfl

/-- **The bit by kind** at a marked store without declarations. -/
theorem Marked.fresh {st : Store} (hm : Marked st) (hd : ∀ n, st.declOf n = 0) (hn : st.natRes = false)
    (hs : st.strRes = (false, false)) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.resBit h = freshBit st.resBit v :=
  (hm.bit h v hv).trans (resOf_fresh hd hn hs v)

/-! ## The whole front, from the empty store -/

/-- **What is known of the marks behind the front**: they are the makers', no name is declared, no literal flag is
set. -/
structure FrontMarks (st : Store) : Prop where
  marked : Marked st
  decl : ∀ n, st.declOf n = 0
  natRes : st.natRes = false
  strRes : st.strRes = (false, false)

/-- The bit by kind behind the front. -/
theorem FrontMarks.bit {st : Store} (hf : FrontMarks st) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.resBit h = freshBit st.resBit v :=
  hf.marked.fresh hf.decl hf.natRes hf.strRes hv

/-- **The table run and the reading together**: from the empty store, the marks behind the front are the makers'. -/
theorem frontMarks_empty2 {room : Room} {cap : Nat} (hc1 : 2 ≤ cap) (hc2 : cap ≤ 2 ^ 32) {rN : BiSt}
    {p0 p1 p2 p3 : PState} {ls1 ls2 : List (List UInt8)}
    (hr : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN)
    (h0 : startMF2 rN.st = .ok p0)
    (h1 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p0 ls1 p1)
    (h2 : startMF2 p1.st = .ok p2)
    (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 ls2 p3) : FrontMarks p3.st := by
  obtain ⟨hwf, g0, hm⟩ := runMarked_empty2 hc1 hc2 hr
  have g := g0.trans (ConLecheX86.F2.Compose.FrPost.Grows.frontGrows hwf h0 h1 h2 h3).2
  refine ⟨frontMarked hwf h0 h1 h2 h3 hm, fun n => ?_, g.natRes, g.strRes⟩
  unfold Store.declOf
  rw [g.decl]
  simp [Store.empty2]

/-! ## At the facts behind `fr_main` -/

section Post

open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.F2.Prove.F10.FrMainC16 (Args Out)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)

variable [XHost]

/-- **The marks behind `fr_main`**, for every ghost whose table run is the pinned one from the empty store. -/
theorem marked_of_postFactsJ {T : BiTabs} {F : ConLecheX86.F2.Prove.F1.PgView.RestFam} {H : HoistSpec} {room : Room}
    {preB : List (BitVec 8)} {x : Args T F H} {g : Out T F H} {S B : BitVec 64} {cap : Nat} (hc1 : 2 ≤ cap)
    (hc2 : cap ≤ 2 ^ 32) (hbs : x.bi.bs = biStrs) (hws : x.bi.mws = biSteps)
    (hr0 : x.bi.r0 = ⟨Store.empty2 cap, emptyH, []⟩)
    (h : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB x g S B) : FrontMarks g.p3.st := by
  obtain ⟨hr, h0, h1, h2, h3, -⟩ := h
  rw [hbs, hws, hr0] at hr
  exact frontMarks_empty2 hc1 hc2 hr h0 h1 h2 h3

end Post

end ConLecheX86.F2.Compose.FrPost.FrontMarked
