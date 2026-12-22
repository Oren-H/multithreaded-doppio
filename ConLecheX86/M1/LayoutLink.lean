module

public import ConLecheX86.M1.Store
public import ConLecheX86.M1.Layout

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Layout

theorem words_bvar (i : Nat) : (Node.e (.bvar i)).words = NW_BVAR := rfl
theorem words_fvar (i : Nat) (t : Handle) : (Node.e (.fvar i t)).words = NW_FVAR := rfl
theorem words_sort (u : Handle) : (Node.e (.sort u)).words = NW_SORT := rfl
theorem words_const (n us : Handle) : (Node.e (.const n us)).words = NW_CONST := rfl
theorem words_app (f a : Handle) : (Node.e (.app f a)).words = NW_APP := rfl
theorem words_lam (t b : Handle) : (Node.e (.lam t b)).words = NW_BIN := rfl
theorem words_forallE (t b : Handle) : (Node.e (.forallE t b)).words = NW_BIN := rfl
theorem words_letE (t v b : Handle) : (Node.e (.letE t v b)).words = NW_LET := rfl
theorem words_proj (s : Handle) (i : Nat) (e : Handle) : (Node.e (.proj s i e)).words = NW_PROJ := rfl
theorem words_strLit (s : Handle) : (Node.e (.strLit s)).words = NW_STRLIT := rfl

theorem words_natLit (v : Nat) :
    (Node.e (.natLit v)).words = if v < 2 ^ 64 then NW_NATLIT else NW_BIGNAT_BASE + limbs v := rfl

theorem words_level (l : NodeL) : (Node.l l).words = NW_LEVEL := rfl

theorem words_levels (us : List Handle) :
    (Node.ls us).words = NW_LLIST_BASE + (us.length + 1) / 2 := rfl

theorem words_nanon : (Node.n .anonymous).words = NW_NAME := rfl
theorem words_nstr (p s : Handle) : (Node.n (.str p s)).words = NW_NAME := rfl
theorem words_nnum (p : Handle) (k : Nat) : (Node.n (.num p k)).words = NW_NNUM := rfl

theorem words_string (x : String) : (Node.s x).words = NW_STR_BASE + (x.utf8ByteSize + 7) / 8 := rfl

theorem fits_bvar (i : Nat) : (Node.e (.bvar i)).fits = decide (i < BVAR_LIMIT) := rfl

theorem satLbr_eq : satLbr = RANGE_SAT := rfl

end ConLecheX86.Link
