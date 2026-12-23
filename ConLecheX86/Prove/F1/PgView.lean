import ConLecheX86.Prove.F1.PsView
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F1.ObjView
import ConLecheX86.Prove.F1.PsStr
import ConLecheX86.Prove.F1.PgTables
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.Prove.F1.PgView

open ConLecheX86.Prove.F1.PsView (RestView)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc DeclsOK)

/-! ## The family of views -/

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
    exprEntry p i r = .ok p' → ok pre p' wi
  ro : SepProp
  roPlain : ROPlain ro
  noRO : ∀ S wi, SepProp.NoRO (cells S wi)
  /-- What every call of the line reader keeps of the image. -/
  keep : Img → Img → Prop
  keep_refl : ∀ wi, keep wi wi
  keep_trans : ∀ {a b c : Img}, keep a b → keep b c → keep a c

/-- An expression line keeps the declaration records. -/
theorem exprEntry_decls {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntry p i r = .ok p') :
    p'.decls = p.decls := by
  simp only [exprEntry, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- `DeclCells` holds read-write cells only. -/
theorem declCells_noRO (S : BitVec 64) (d : DeclImg) : SepProp.NoRO (DeclCells S d) :=
  .sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _)
    (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsToWords64 _ _)
      (.pointsToWords64 _ _)))))))

variable [XHost]

/-- **The view of a stream parsed after the records `pre`.** -/
def RestFam.view (F : RestFam) (pre : Array DeclH) : RestView where
  Img := F.Img
  cells S wi := DeclCells S (F.d wi) ∗ F.cells S wi
  ok p wi := DeclsOK (pre ++ p.decls) (F.d wi) ∧ F.ok pre p wi
  acc S wi := DeclAcc S (F.d wi) ∧ F.acc S wi
  keepE := fun ⟨hd, hk⟩ he => ⟨(exprEntry_decls he) ▸ hd, F.keepE hk he⟩
  ro := F.ro
  roPlain := F.roPlain
  noRO S wi := .sepConj (declCells_noRO S (F.d wi)) (F.noRO S wi)
  keep := F.keep
  keep_refl := F.keep_refl
  keep_trans := F.keep_trans

omit [XHost] in
/-- A declaration record pushed: the view's records grow by it. -/
theorem append_push (pre ds : Array DeclH) (dh : DeclH) : (pre ++ ds).push dh = pre ++ ds.push dh := by
  exact Array.push_append

/-! ## The store's literal flags: kept by every intern -/

omit [XHost] in
/-- An intern keeps the store's two literal flags. -/
theorem intern_litFlags {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [XHost] in
theorem liftO_intern_litFlags {st : Store} {v : Node} {x : Handle × Store}
    (he : liftO (st.intern v) = .ok x) : x.2.natRes = st.natRes ∧ x.2.strRes = st.strRes := by
  obtain ⟨h0, st0⟩ := x
  cases hi : st.intern v with
  | none => rw [hi] at he; cases he
  | some a => rw [hi] at he; cases he; exact intern_litFlags hi

omit [XHost] in
/-- An expression's node keeps the store's two literal flags. -/
theorem exprNode_litFlags {p : PState} {r : ExprRec} {h : Handle} {st' : Store}
    (he : exprNode p r = .ok (h, st')) : st'.natRes = p.st.natRes ∧ st'.strRes = p.st.strRes := by
  cases r <;> simp only [exprNode, bind, Except.bind] at he
  case const n us =>
    split at he
    · cases he
    split at he
    · cases he
    split at he
    · cases he
    rename_i x hx
    have h1 := liftO_intern_litFlags he
    have h2 := liftO_intern_litFlags hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  case strVal s | byteArrayVal s =>
    split at he
    · cases he
    rename_i x hx
    have h1 := liftO_intern_litFlags he
    have h2 := liftO_intern_litFlags hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  all_goals (repeat' split at he) <;> first | (cases he; done) | exact liftO_intern_litFlags he

omit [XHost] in
/-- An expression line keeps the store's two literal flags. -/
theorem exprEntry_litFlags {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntry p i r = .ok p') :
    p'.st.natRes = p.st.natRes ∧ p'.st.strRes = p.st.strRes := by
  simp only [exprEntry, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x hx
      cases h
      exact exprNode_litFlags hx

omit [XHost] in
/-- An expression line keeps the name map. -/
theorem exprEntry_names {p p' : PState} {i : Nat} {r : ExprRec} (h : exprEntry p i r = .ok p') :
    p'.names = p.names := by
  simp only [exprEntry, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

omit [XHost] in
/-- `LitResOK` is kept by a store with the same two flags. -/
theorem litResOK_of_flags {st st' : Store} {lr : BitVec 64} (hl : LitResOK st lr) (hn : st'.natRes = st.natRes)
    (hs : st'.strRes = st.strRes) : LitResOK st' lr := by
  unfold LitResOK at *
  rw [hn, hs]; exact hl

omit [XHost] in
/-- A stream's start makes a name map that is not empty (the anonymous name). -/
theorem startM_names {st : Store} {p : PState} (h : startM st = .ok p) : 0 < p.names.size := by
  simp only [startM, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp

omit [XHost] in
/-- A stream's start keeps the store's two literal flags. -/
theorem startM_litFlags {st : Store} {p : PState} (h : startM st = .ok p) :
    p.st.natRes = st.natRes ∧ p.st.strRes = st.strRes := by
  simp only [startM, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i _ x1 hx1 _ x2 hx2
      cases h
      have h1 := liftO_intern_litFlags hx2
      have h2 := liftO_intern_litFlags hx1
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ## The concrete family -/

/-- **The image of the line reader's cells besides DECL/BLOCK.** -/
structure LImg where
  /-- LREC, the 12 words at `S + 1280`. -/
  lr : List (BitVec 64)
  /-- The reader's cells (`S + 56`, `S + 64`, LISTBUF, INDBUF, RULEBUF). -/
  c : Obj.Cells
  /-- STRBUF's base and bytes. -/
  sbase : BitVec 64
  sbuf : List (BitVec 8)
  /-- XSTK's base and limit (`pg_meta`'s stack). -/
  xB : BitVec 64
  xlim : BitVec 64
  /-- The literal word `S + 704`. -/
  lit : BitVec 64
  /-- ORD's base and words (`pi_validate`'s output, read by `pa_ind_build`). -/
  ob : BitVec 64
  ow : List (BitVec 64)
  /-- DECL / BLOCK. -/
  d : DeclImg

/-- XSTK's size in bytes. -/
def LImg.xcap (wi : LImg) : Nat := wi.xlim.toNat - wi.xB.toNat

/-- **The cells** (besides DECL/BLOCK). -/
def LCells (S : BitVec 64) (wi : LImg) : SepProp :=
  ((S + 1280#64) ↦₆₄* wi.lr) ∗ Obj.ObjCells S wi.c ∗ ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗
    ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗ ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗ ((S + 1616#64) ↦₆₄ wi.sbase) ∗
    (wi.sbase ↦ₛ wi.sbuf) ∗ ((S + 680#64) ↦₆₄ wi.xB) ∗ ((S + 688#64) ↦₆₄ wi.xlim) ∗ memRegion wi.xB wi.xcap ∗
    LitCell S wi.lit ∗ ((S + 824#64) ↦₆₄ wi.ob) ∗ ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗
    (wi.ob ↦₆₄* wi.ow)

omit [XHost] in
theorem LCells_def (S : BitVec 64) (wi : LImg) :
    LCells S wi = (((S + 1280#64) ↦₆₄* wi.lr) ∗ Obj.ObjCells S wi.c ∗ ((S + 752#64) ↦₆₄ wi.c.LA.b) ∗
      ((S + 776#64) ↦₆₄ wi.c.IA.b) ∗ ((S + 800#64) ↦₆₄ wi.c.RA.b) ∗ ((S + 1616#64) ↦₆₄ wi.sbase) ∗
      (wi.sbase ↦ₛ wi.sbuf) ∗ ((S + 680#64) ↦₆₄ wi.xB) ∗ ((S + 688#64) ↦₆₄ wi.xlim) ∗
      memRegion wi.xB wi.xcap ∗ LitCell S wi.lit ∗ ((S + 824#64) ↦₆₄ wi.ob) ∗
      ((S + 832#64) ↦₆₄ (wi.ob + BitVec.ofNat 64 (8 * wi.ow.length))) ∗ (wi.ob ↦₆₄* wi.ow)) := by rw [LCells]

/-- **The facts of the image**: the literal word stands for the store's flags, LREC is 12 words, the areas
are well formed, STRBUF is 2²⁸ bytes, XSTK does not wrap. (They do not depend on the records before.) -/
structure LOK (p : PState) (wi : LImg) : Prop where
  lit : LitResOK p.st wi.lit
  lr : wi.lr.length = 12
  areas : wi.c.OK
  sbuf : wi.sbuf.length = 2 ^ 28
  xle : wi.xB.toNat ≤ wi.xlim.toNat
  ord : wi.ob.toNat + 8 * wi.ow.length < 2 ^ 64
  /-- LISTBUF's words below `2 ^ 32` (R0's capacity; `pa_ind_res` asks it). -/
  lw32 : wi.c.LA.W.length < 2 ^ 32
  /-- NAMEMAP is not empty (the anonymous name from the stream's start; lines only push): `pa_ind_build` reads
  its word 0 for an inductive block with no type. -/
  nn0 : 0 < p.names.size
  /-- INDBUF is not at address 0 (`pi_validate` asks it). -/
  ib0 : 0 < wi.c.IA.b.toNat
  /-- The block area does not wrap (`pa_ind_build` asks it). -/
  bb64 : wi.d.bb.toNat + 8 * wi.d.bcap < 2 ^ 64
  /-- The declaration area does not wrap (four words per record; `DeclShape`'s DECL no-wrap at the junction
  front → fold). -/
  db64 : wi.d.db.toNat + 32 * wi.d.cap < 2 ^ 64
  dcap32 : wi.d.cap < 2 ^ 32

/-- **The access facts**: the state block (4096 bytes, as `StoreAcc`), the reader's cells, STRBUF, XSTK, ORD, and
the read-only data (`pg_line`'s five tables, `PgTables.TabAcc`; `ps_str__cls`; the descriptors are in `ObjAcc`). -/
def LAcc (S : BitVec 64) (wi : LImg) : Prop :=
  WrOK S 4096 ∧ Obj.ObjAcc S wi.c ∧ WrOK wi.sbase (2 ^ 28) ∧ WrOK wi.xB wi.xcap ∧ WrOK wi.ob (8 * wi.ow.length) ∧
    PgTables.TabAcc ∧ RdOK PsStr.clsAddr 512

/-- **The read-only data**: `pg_line`'s tables, `ps_str__cls`, the descriptors. -/
def LRo : SepProp := PgTables.TabImg ∗ (PsStr.clsAddr ↦ᵣ PsStr.clsBytes) ∗ Desc.DescImg

theorem LRo_def : LRo = (PgTables.TabImg ∗ (PsStr.clsAddr ↦ᵣ PsStr.clsBytes) ∗ Desc.DescImg) := by rw [LRo]

theorem LRo_plain : ROPlain LRo := by
  rw [LRo_def]
  refine .sepConj PgTables.TabImg_plain (.sepConj (.pointsToBytesRO _ _) ?_)
  exact .sepConj (.pointsToWords64RO _ _) (.sepConj (.pointsToWords64RO _ _) (.sepConj (.pointsToWords64RO _ _)
    (.sepConj (.pointsToWords64RO _ _) (.pointsToWords64RO _ _))))

omit [XHost] in
theorem LCells_noRO (S : BitVec 64) (wi : LImg) : SepProp.NoRO (LCells S wi) := by
  have hA : ∀ (o1 o2 : Nat) (A : Obj.Area), SepProp.NoRO (Obj.AreaCells S o1 o2 A) := fun o1 o2 A => by
    rw [Obj.AreaCells_def]; exact .sepConj (.pointsToWords64 _ _) (.sepConj (.pointsTo64 _ _) (.pointsTo64 _ _))
  have hO : SepProp.NoRO (Obj.ObjCells S wi.c) := by
    rw [Obj.ObjCells_def]
    exact .sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (hA _ _ _) (.sepConj (hA _ _ _)
      (hA _ _ _))))
  rw [LCells_def]
  exact .sepConj (.pointsToWords64 _ _) (.sepConj hO (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _)
    (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.pointsToBytes _ _) (.sepConj
      (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.sepConj (.memRegion _ _) (.sepConj (.pointsTo64 _ _) (.sepConj
      (.pointsTo64 _ _) (.sepConj (.pointsTo64 _ _) (.pointsToWords64 _ _)))))))))))))

omit [XHost] in
/-- An expression line keeps `LOK`. -/
theorem LOK.keepE {p p' : PState} {i : Nat} {r : ExprRec} {wi : LImg} (hk : LOK p wi)
    (he : exprEntry p i r = .ok p') : LOK p' wi :=
  ⟨litResOK_of_flags hk.lit (exprEntry_litFlags he).1 (exprEntry_litFlags he).2, hk.lr, hk.areas, hk.sbuf, hk.xle, hk.ord, hk.lw32,
    (exprEntry_names he) ▸ hk.nn0, hk.ib0, hk.bb64, hk.db64, hk.dcap32⟩

omit [XHost] in
/-- **What the line reader keeps** from a call's entry `wi` to its return `wi'`: the stack-limit word `S + 56` and the literal word `S + 704` unchanged (they are only read), the fuel
word `S + 64` not raised (`pi_natlist`, `pi_obj`, `pi_objlist` lower it by one per element and give up below 0). -/
def LKeep (wi wi' : LImg) : Prop :=
  wi'.c.slim = wi.c.slim ∧ wi'.lit = wi.lit ∧ wi'.c.fuel.toNat ≤ wi.c.fuel.toNat

omit [XHost] in
theorem LKeep.refl (wi : LImg) : LKeep wi wi := ⟨rfl, rfl, Nat.le_refl _⟩

omit [XHost] in
theorem LKeep.trans {a b c : LImg} (h1 : LKeep a b) (h2 : LKeep b c) : LKeep a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h2.2.2 h1.2.2⟩

/-- **The family of the line reader's views.** -/
def lineF : RestFam where
  Img := LImg
  d wi := wi.d
  cells := LCells
  ok _ p wi := LOK p wi
  acc := LAcc
  keepE := fun hk he => LOK.keepE hk he
  ro := LRo
  roPlain := LRo_plain
  noRO := LCells_noRO
  keep := LKeep
  keep_refl := LKeep.refl
  keep_trans := LKeep.trans

theorem lineF_ro : lineF.ro = LRo := rfl

end ConLecheX86.Prove.F1.PgView
