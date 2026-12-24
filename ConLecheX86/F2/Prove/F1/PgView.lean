import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.OwnLines
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F1.ObjView
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.PgView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PgView
open_if_ns ConLecheX86.Prove.F1.PgView
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgView

open ConLecheX86.F2.Prove.F1.PsView (RestView)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-- **A family of views of the line reader's cells**, indexed by the records `pre` made before the stream. -/
structure RestFam where
  Img : Type
  /-- The declaration area (DECL, BLOCK) of an image. -/
  d : Img → DeclImg
  /-- The cells besides DECL/BLOCK (read-write cells only). -/
  cells : BitVec 64 → Img → SepProp
  ok : Array DeclH → PState → Img → Prop
  acc : BitVec 64 → Img → Prop
  keepE : ∀ {pre : Array DeclH} {p p' : PState} {i : Nat} {r : ExprRec} {wi : Img}, ok pre p wi →
    exprEntryF2 p i r = .ok p' → ok pre p' wi
  ro : SepProp
  roPlain : ROPlain ro
  noRO : ∀ S wi, SepProp.NoRO (cells S wi)
  /-- The literal word `S_LIT_RES` of an image, and the cells without it. -/
  lit : Img → BitVec 64
  cellsR : BitVec 64 → Img → SepProp
  cells_lit : ∀ S wi, cells S wi = (LitCell S (lit wi) ∗ cellsR S wi)
  /-- What every call of the line reader keeps of the image. -/
  keep : Img → Img → Prop
  keep_refl : ∀ wi, keep wi wi
  keep_trans : ∀ {a b c : Img}, keep a b → keep b c → keep a c

/-- An expression line keeps the declaration records. -/
theorem exprEntry_decls {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntryF2 p i r = .ok p') :
    p'.decls = p.decls := by
  simp only [exprEntryF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

variable [XHost]

/-- **The view of a stream parsed after the records `pre`.** -/
def RestFam.view (F : RestFam) (pre : Array DeclH) : RestView where
  Img := F.Img
  cells S wi := DeclCells S (F.d wi) ∗ F.cells S wi
  ok p wi := (DeclsOK (pre ++ p.decls) (F.d wi) ∧ ConLecheX86.F2.Prove.F1.Masks.OwnL p.st (F.d wi)) ∧ F.ok pre p wi
  acc S wi := DeclAcc S (F.d wi) ∧ F.acc S wi
  keepE := fun ⟨⟨hd, hw⟩, hk⟩ he => ⟨⟨(ConLecheX86.F2.Prove.F1.PgView.exprEntry_decls he) ▸ hd, hw.expr he⟩, F.keepE hk he⟩
  ro := F.ro
  roPlain := F.roPlain
  noRO S wi := .sepConj (declCells_noRO S (F.d wi)) (F.noRO S wi)
  keep := F.keep
  keep_refl := F.keep_refl
  keep_trans := F.keep_trans

theorem RestFam.view_ok (F : RestFam) (pre : Array DeclH) (p : PState) (wi : F.Img) :
    (F.view pre).ok p wi = ((DeclsOK (pre ++ p.decls) (F.d wi) ∧ ConLecheX86.F2.Prove.F1.Masks.OwnL p.st (F.d wi)) ∧ F.ok pre p wi) := rfl

theorem RestFam.view_ro (F : RestFam) (pre : Array DeclH) : (F.view pre).ro = F.ro := rfl

/-! ## The store's literal flags: kept by every intern -/

omit [XHost] in
/-- An intern keeps the store's two literal flags. -/
theorem intern_litFlags {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [XHost] in
/-- A fixed-kind intern (`intern2`, the second-form makers' `internE2` / `internL2` / ...) keeps the two flags. -/
theorem intern2_litFlags {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [XHost] in
/-- A lifted intern that keeps the two flags keeps them through `liftO`. -/
theorem liftO_flags {st : Store} {o : Option (Handle × Store)} {x : Handle × Store}
    (ho : ∀ {h : Handle} {st' : Store}, o = some (h, st') → st'.natRes = st.natRes ∧ st'.strRes = st.strRes)
    (he : liftO o = .ok x) : x.2.natRes = st.natRes ∧ x.2.strRes = st.strRes := by
  obtain ⟨h0, st0⟩ := x
  cases hi : o with
  | none => rw [hi] at he; cases he
  | some a => rw [hi] at he; cases he; exact ho hi

omit [XHost] in
theorem liftO_intern_litFlags {st : Store} {v : Node} {x : Handle × Store}
    (he : liftO (st.internC2 v) = .ok x) : x.2.natRes = st.natRes ∧ x.2.strRes = st.strRes :=
  liftO_flags intern_litFlags he

omit [XHost] in
/-- An expression's node keeps the store's two literal flags. -/
theorem exprNode_litFlags {p : PState} {r : ExprRec} {h : Handle} {st' : Store}
    (he : exprNodeMkF2 p r = .ok (h, st')) : st'.natRes = p.st.natRes ∧ st'.strRes = p.st.strRes := by
  cases r <;> simp only [exprNodeMkF2, bind, Except.bind] at he
  case const n us =>
    split at he
    · cases he
    split at he
    · cases he
    split at he
    · cases he
    rename_i x hx
    have h1 : (h, st').2.natRes = x.2.natRes ∧ (h, st').2.strRes = x.2.strRes := by
      first | exact liftO_flags intern2_litFlags he | exact liftO_flags intern_litFlags he
    have h2 : x.2.natRes = p.st.natRes ∧ x.2.strRes = p.st.strRes := by
      first | exact liftO_flags intern2_litFlags hx | exact liftO_flags intern_litFlags hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  case strVal s =>
    split at he
    · cases he
    rename_i x hx
    have h1 : (h, st').2.natRes = x.2.natRes ∧ (h, st').2.strRes = x.2.strRes := by
      first | exact liftO_flags intern2_litFlags he | exact liftO_flags intern_litFlags he
    have h2 : x.2.natRes = p.st.natRes ∧ x.2.strRes = p.st.strRes := by
      first | exact liftO_flags intern2_litFlags hx | exact liftO_flags intern_litFlags hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  case byteArrayVal b =>
    split at he
    · cases he
    rename_i x hx
    have h1 : (h, st').2.natRes = x.2.natRes ∧ (h, st').2.strRes = x.2.strRes := by
      first | exact liftO_flags intern2_litFlags he | exact liftO_flags intern_litFlags he
    have h2 : x.2.natRes = p.st.natRes ∧ x.2.strRes = p.st.strRes := by
      first | exact liftO_flags intern2_litFlags hx | exact liftO_flags intern_litFlags hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  all_goals (repeat' split at he) <;> first | (cases he; done) | exact liftO_flags intern2_litFlags he |
    exact liftO_flags intern_litFlags he

omit [XHost] in
/-- An expression line keeps the store's two literal flags. -/
theorem exprEntry_litFlags {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntryF2 p i r = .ok p') :
    p'.st.natRes = p.st.natRes ∧ p'.st.strRes = p.st.strRes := by
  simp only [exprEntryF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x hx
      cases h
      exact exprNode_litFlags hx

omit [XHost] in
/-- An expression line keeps the name map. -/
theorem exprEntry_names {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntryF2 p i r = .ok p') :
    p'.names = p.names := by
  simp only [exprEntryF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

omit [XHost] in
/-- A stream's start makes a name map that is not empty (the anonymous name). -/
theorem startM_names {st : Store} {p : PState} (h : startMF2 st = .ok p) : 0 < p.names.size := by
  simp only [startMF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp

omit [XHost] in
/-- A stream's start keeps the store's two literal flags. -/
theorem startM_litFlags {st : Store} {p : PState} (h : startMF2 st = .ok p) :
    p.st.natRes = st.natRes ∧ p.st.strRes = st.strRes := by
  simp only [startMF2, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i _ x1 hx1 _ x2 hx2
      cases h
      have h1 : x2.2.natRes = x1.2.natRes ∧ x2.2.strRes = x1.2.strRes := by
        first | exact liftO_flags intern2_litFlags hx2 | exact liftO_flags intern_litFlags hx2
      have h2 : x1.2.natRes = st.natRes ∧ x1.2.strRes = st.strRes := by
        first | exact liftO_flags intern2_litFlags hx1 | exact liftO_flags intern_litFlags hx1
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## The concrete family -/

omit [XHost] in
/-- An expression line keeps `LOK`. -/
theorem LOK.keepE {p p' : PState} {i : Nat} {r : ExprRec} {wi : LImg} (hk : LOK p wi)
    (he : exprEntryF2 p i r = .ok p') : LOK p' wi :=
  ⟨litResOK_of_flags hk.lit (exprEntry_litFlags he).1 (exprEntry_litFlags he).2, hk.lr, hk.areas, hk.sbuf, hk.xle, hk.ord, hk.lw32,
    (exprEntry_names he) ▸ hk.nn0, hk.ib0, hk.bb64, hk.db64, hk.dcap32⟩

omit [XHost] in
/-- The line reader's cells without the literal word. -/
def LCellsR (S : BitVec 64) (wi : LImg) : SepProp :=
  ((S + 1280#64) ↦₆₄* wi.lr) ∗ ConLecheX86.Prove.F1.Obj.ObjCells S wi.c ∗ ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗
    ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗ ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗ ((S + 1616#64) ↦₆₄ wi.sbase) ∗
    (wi.sbase ↦ₛ wi.sbuf) ∗ ((S + 680#64) ↦₆₄ wi.xB) ∗ ((S + 688#64) ↦₆₄ wi.xlim) ∗ memRegion wi.xB wi.xcap ∗
    ((S + 824#64) ↦₆₄ wi.ob) ∗ ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗
    (wi.ob ↦₆₄* wi.ow)

omit [XHost] in
/-- The literal word out of the line reader's cells. -/
theorem LCells_lit (S : BitVec 64) (wi : LImg) : LCells S wi = (LitCell S wi.lit ∗ LCellsR S wi) := by
  rw [LCells_def, LCellsR]
  ac_rfl

/-- **The family of the line reader's views.** -/
def lineF : RestFam where
  Img := LImg
  d wi := wi.d
  cells := LCells
  ok _ p wi := LOK p wi
  acc := LAcc
  keepE := fun hk he => ConLecheX86.F2.Prove.F1.PgView.LOK.keepE hk he
  ro := LRo
  roPlain := LRo_plain
  noRO := LCells_noRO
  lit wi := wi.lit
  cellsR := LCellsR
  cells_lit := LCells_lit
  keep := LKeep
  keep_refl := LKeep.refl
  keep_trans := LKeep.trans

theorem lineF_ro : lineF.ro = LRo := rfl

end ConLecheX86.F2.Prove.F1.PgView
