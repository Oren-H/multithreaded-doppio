import ConLecheX86.Prove.F1.IdMaps

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Decl

/-! ## The image and the cells -/

/-- The image of the declaration area: DECL (base, words, record count, record capacity) and BLOCK (base,
words, next free word, word capacity). -/
structure DeclImg where
  db : BitVec 64
  dw : List (BitVec 64)
  n : Nat
  cap : Nat
  bb : BitVec 64
  bw : List (BitVec 64)
  top : Nat
  bcap : Nat

/-- The cells of the declaration area: six state words at literal offsets of `S`, then the two word lists. -/
def DeclCells (S : BitVec 64) (d : DeclImg) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
    ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw) ∗ (d.bb ↦₆₄* d.bw)

variable [XHost] in
def DeclAcc (S : BitVec 64) (d : DeclImg) : Prop :=
  WrOK S 4096 ∧ WrOK d.db (8 * d.dw.length) ∧ WrOK d.bb (8 * d.bw.length)

variable [XHost] in
/-- The bytes a step of the fold may access: the state block, and DECL and BLOCK to READ: no step of it writes a record. -/
def DeclRd (S : BitVec 64) (d : DeclImg) : Prop :=
  WrOK S 4096 ∧ RdOK d.db (8 * d.dw.length) ∧ RdOK d.bb (8 * d.bw.length)

variable [XHost] in
theorem DeclAcc.rd {S : BitVec 64} {d : DeclImg} (h : DeclAcc S d) : DeclRd S d := ⟨h.1, RdOK.of_wr h.2.1, RdOK.of_wr h.2.2⟩

/-! ## The u32 lists of BLOCK -/

/-- The u32 at u32-index `j` from word `o` of a word list (little-endian: index `2i` is the low half of word
`o + i`, index `2i + 1` its high half). -/
def u32At (ws : List (BitVec 64)) (o j : Nat) : Nat :=
  (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32

/-- The words a u32 list of `k` handles takes (its count, then the `k` handles): `⌈(k + 1) / 2⌉`. -/
def lpsWords (k : Nat) : Nat := (k + 2) / 2

/-- **A level-parameter list at word `o` of BLOCK** (pa_lps's form): below `top`, a u32 count `|l|`, then the
handles of `l` in order. -/
def LpsAt (ws : List (BitVec 64)) (top o : Nat) (l : List Handle) : Prop :=
  o + lpsWords l.length ≤ top ∧ u32At ws o 0 = l.length ∧ ∀ i (hi : i < l.length), u32At ws o (i + 1) = l[i]

/-- A declaration's common data: `w1` = name | the offset of its lps list << 32, and the type handle `ty`. -/
def CVAt (ws : List (BitVec 64)) (top : Nat) (w1 : BitVec 64) (ty : Nat) (cv : CValH) : Prop :=
  w1.toNat % 2 ^ 32 = cv.name ∧ LpsAt ws top (w1.toNat / 2 ^ 32) cv.lps ∧ ty = cv.type

/-- DEF's hints kind: 0 opaque, 1 abbrev, 2 regular. -/
def hintCode : ReducibilityHint → Nat
  | .opaque => 0
  | .abbrev => 1
  | .regular _ => 2

/-- DEF's `w3`: the regular height, else 0. -/
def hintHeight : ReducibilityHint → Nat
  | .regular n => n
  | _ => 0

def quotCode : QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3
  | .sound => 4

/-- The kind byte of a record (DK_*): what `decl_kind` reads. -/
def declTag : DeclH → Nat
  | .axiomDecl .. => 1
  | .defnDecl .. => 2
  | .thmDecl .. => 3
  | .opaqueDecl .. => 4
  | .quotDecl .. => 5
  | .indDecl .. => 6

def flagBits : Option IndFlags → Nat
  | none => 0
  | some f => 256 + 512 * f.isImpredicative.toNat + 1024 * f.isK.toNat + 2048 * f.hasProjections.toNat +
      4096 * f.hasEta.toNat + 8192 * f.hasLargeElim.toNat

/-! ## The inductive block -/

/-- The words of one member in BLOCK: 4, and 2 per rule after a recursor. -/
def ciWords : CInfoH → Nat
  | .recInfo _ _ _ _ rules => 4 + 2 * rules.length
  | _ => 4

/-- The kind code of a member (CI_*): TYPE 1, CTOR 2, REC 3 (0: no member kind of a block). -/
def ciKind : CInfoH → Nat
  | .indInfo .. => 1
  | .ctorInfo .. => 2
  | .recInfo .. => 3
  | _ => 0

/-- The rules of a recursor at word `p` of BLOCK: two words each, (ctor | nfields << 32), rhs; every rule
`.plain` (the parser makes no other). -/
def RulesAt (ws : List (BitVec 64)) : Nat → List RecRuleH → Prop
  | _, [] => True
  | p, ru :: rs => (ws.getD p 0#64).toNat = ru.ctor + 2 ^ 32 * ru.nfields ∧ ru.ctor < 2 ^ 32 ∧
      (ws.getD (p + 1) 0#64).toNat = ru.rhs ∧ ru.fire = .plain ∧ RulesAt ws (p + 2) rs

/-- **One member of a block** at word `p` of BLOCK: TYPE, CTOR or REC; the lps lists below `top`. -/
def MemberAt (ws : List (BitVec 64)) (top p : Nat) : CInfoH → Prop
  | .indInfo cv caps =>
      (ws.getD p 0#64).toNat = 1 + flagBits caps.flags ∧ caps = { flags := caps.flags } ∧
      CVAt ws top (ws.getD (p + 1) 0#64) (ws.getD (p + 2) 0#64).toNat cv ∧ (ws.getD (p + 3) 0#64).toNat = 0
  | .ctorInfo cv nP nF T =>
      (ws.getD p 0#64).toNat = 2 ∧
      CVAt ws top (ws.getD (p + 1) 0#64) ((ws.getD (p + 2) 0#64).toNat % 2 ^ 32) cv ∧
      (ws.getD (p + 2) 0#64).toNat / 2 ^ 32 = T ∧ (ws.getD (p + 3) 0#64).toNat = nP + 2 ^ 32 * nF ∧ nP < 2 ^ 32
  | .recInfo cv major pre isK rules =>
      (ws.getD p 0#64).toNat = 3 + 256 * isK.toNat ∧
      CVAt ws top (ws.getD (p + 1) 0#64) ((ws.getD (p + 2) 0#64).toNat % 2 ^ 32) cv ∧
      (ws.getD (p + 2) 0#64).toNat / 2 ^ 32 = rules.length ∧
      (ws.getD (p + 3) 0#64).toNat = major + 2 ^ 32 * pre ∧ major < 2 ^ 32 ∧ RulesAt ws (p + 4) rules
  | _ => False

/-- The members of a block, one after the other from word `p`. -/
def MembersAt (ws : List (BitVec 64)) (top : Nat) : Nat → List CInfoH → Prop
  | _, [] => True
  | p, m :: ms => MemberAt ws top p m ∧ MembersAt ws top (p + ciWords m) ms

/-- The words of a block's members. -/
def membersWords : List CInfoH → Nat
  | [] => 0
  | m :: ms => ciWords m + membersWords ms

/-- **An inductive block at word `o` of BLOCK**: the header word nT | nC << 16 | nR << 32 (each below 2^16),
then the members: nT TYPEs, nC CTORs, nR RECs, all below `top`. -/
def BlockAt (ws : List (BitVec 64)) (top o : Nat) (block : List CInfoH) : Prop :=
  ∃ nT nC nR, nT < 2 ^ 16 ∧ nC < 2 ^ 16 ∧ nR < 2 ^ 16 ∧ block.length = nT + nC + nR ∧
    (ws.getD o 0#64).toNat = nT + 2 ^ 16 * nC + 2 ^ 32 * nR ∧
    (∀ i (hi : i < block.length), ciKind block[i] = if i < nT then 1 else if i < nT + nC then 2 else 3) ∧
    o + 1 + membersWords block ≤ top ∧ MembersAt ws top (o + 1) block

/-- The first TYPE's name and lps of a block (DECL `w1` of an IND record), if there is one. -/
def firstType : List CInfoH → Option CValH
  | .indInfo cv _ :: _ => some cv
  | _ => none

/-! ## A DECL record -/

def ownBit (w0 : BitVec 64) : Nat := w0.toNat / 2 ^ 62 % 2

theorem ownBit_le (w0 : BitVec 64) : ownBit w0 ≤ 1 := by unfold ownBit; omega

def FirstW (w0 : BitVec 64) (n : Nat) : Prop := w0.toNat = n + 2 ^ 62 * ownBit w0

/-- A word without the bit. -/
theorem FirstW.plain {w0 : BitVec 64} {n : Nat} (h : w0.toNat = n) (hn : n < 2 ^ 62) : FirstW w0 n := by
  unfold FirstW ownBit; omega

/-- A word with the bit. -/
theorem FirstW.own {w0 : BitVec 64} {n : Nat} (h : w0.toNat = n + 2 ^ 62) (hn : n < 2 ^ 62) : FirstW w0 n ∧ ownBit w0 = 1 := by
  unfold FirstW ownBit; omega

/-- The kind byte. -/
theorem FirstW.kind {w0 : BitVec 64} {n : Nat} (h : FirstW w0 n) : w0.toNat % 256 = n % 256 := by unfold FirstW at h; omega

/-- The byte of the sub-kind. -/
theorem FirstW.sub {w0 : BitVec 64} {n : Nat} (h : FirstW w0 n) : w0.toNat / 256 % 256 = n / 256 % 256 := by unfold FirstW at h; omega

theorem FirstW.shr {w0 : BitVec 64} {n : Nat} (h : FirstW w0 n) (hn : n < 2 ^ 62) : w0.toNat / 2 ^ 62 = ownBit w0 := by unfold FirstW at h; omega

/-- **A DECL record decodes to `r`**: its four words `w0 .. w3`, with BLOCK `ws` below `top`. -/
def DeclAt (ws : List (BitVec 64)) (top : Nat) (w0 w1 w2 w3 : BitVec 64) : DeclH → Prop
  | .axiomDecl cv => w0.toNat = 1 ∧ CVAt ws top w1 w2.toNat cv ∧ w3.toNat = 0
  | .defnDecl cv v h => FirstW w0 (2 + 256 * hintCode h) ∧ CVAt ws top w1 (w2.toNat % 2 ^ 32) cv ∧
      w2.toNat / 2 ^ 32 = v ∧ w3.toNat = hintHeight h
  | .thmDecl cv v => FirstW w0 3 ∧ CVAt ws top w1 (w2.toNat % 2 ^ 32) cv ∧ w2.toNat / 2 ^ 32 = v ∧
      w3.toNat = 0
  | .opaqueDecl cv v => FirstW w0 4 ∧ CVAt ws top w1 (w2.toNat % 2 ^ 32) cv ∧ w2.toNat / 2 ^ 32 = v ∧
      w3.toNat = 0
  | .quotDecl k cv => w0.toNat = 5 + 256 * quotCode k ∧ CVAt ws top w1 w2.toNat cv ∧ w3.toNat = 0
  | .indDecl block nP => w0.toNat = 6 + 2 ^ 32 * nP ∧ w2.toNat = 0 ∧ BlockAt ws top w3.toNat block ∧
      (match firstType block with
        | some cv => w1.toNat % 2 ^ 32 = cv.name ∧ LpsAt ws top (w1.toNat / 2 ^ 32) cv.lps
        | none => LpsAt ws top (w1.toNat / 2 ^ 32) [])

/-- Record `k` of DECL words `dw`, decoded. -/
def RecAt (dw ws : List (BitVec 64)) (top k : Nat) (r : DeclH) : Prop :=
  DeclAt ws top (dw.getD (4 * k) 0#64) (dw.getD (4 * k + 1) 0#64) (dw.getD (4 * k + 2) 0#64)
    (dw.getD (4 * k + 3) 0#64) r

structure DeclsOK (ds : Array DeclH) (d : DeclImg) : Prop where
  size : d.n = ds.size
  dlen : d.dw.length = 4 * d.cap
  nle : d.n ≤ d.cap
  cap58 : d.cap < 2 ^ 58
  blen : d.bw.length = d.bcap
  tle : d.top ≤ d.bcap
  bcap32 : d.bcap ≤ 2 ^ 32
  recs : ∀ k (hk : k < ds.size), RecAt d.dw d.bw d.top k ds[k]

/-! ## What a reader gets: the kind byte -/

theorem DeclAt.tag {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 r) : w0.toNat % 256 = declTag r := by
  cases r with
  | axiomDecl cv => obtain ⟨h0, -⟩ := h; simp [declTag, h0]
  | defnDecl cv v hh => obtain ⟨h0, -⟩ := h; rw [h0.kind]; simp only [declTag]; omega
  | thmDecl cv v => obtain ⟨h0, -⟩ := h; exact h0.kind
  | opaqueDecl cv v => obtain ⟨h0, -⟩ := h; exact h0.kind
  | quotDecl k cv => obtain ⟨h0, -⟩ := h; simp only [declTag, h0]; omega
  | indDecl b nP => obtain ⟨h0, -⟩ := h; simp only [declTag, h0]; omega

/-! ## Appends keep the earlier records: BLOCK changed only at or above `top` -/

/-- `ws'` agrees with `ws` below `top` (and has its length). -/
def BlkKeep (ws ws' : List (BitVec 64)) (top : Nat) : Prop :=
  ws'.length = ws.length ∧ ∀ j, j < top → ws'.getD j 0#64 = ws.getD j 0#64

theorem BlkKeep.refl (ws : List (BitVec 64)) (top : Nat) : BlkKeep ws ws top := ⟨rfl, fun _ _ => rfl⟩

theorem BlkKeep.trans {ws ws' ws'' : List (BitVec 64)} {top top' : Nat} (h : BlkKeep ws ws' top)
    (h' : BlkKeep ws' ws'' top') (hle : top ≤ top') : BlkKeep ws ws'' top :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j (by omega)).trans (h.2 j hj)⟩

/-- A store at word `j ≥ top` keeps the words below `top`. -/
theorem BlkKeep.set {ws : List (BitVec 64)} {top j : Nat} (hj : top ≤ j) (v : BitVec 64) :
    BlkKeep ws (ws.set j v) top := by
  refine ⟨List.length_set .., fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show j ≠ i by omega)]

theorem u32At_keep {ws ws' : List (BitVec 64)} {top o j : Nat} (h : BlkKeep ws ws' top) (hj : o + j / 2 < top) :
    u32At ws' o j = u32At ws o j := by
  unfold u32At; rw [h.2 _ hj]

theorem LpsAt.keep {ws ws' : List (BitVec 64)} {top top' o : Nat} {l : List Handle} (hl : LpsAt ws top o l)
    (h : BlkKeep ws ws' top) (hle : top ≤ top') : LpsAt ws' top' o l := by
  obtain ⟨hb, h0, hi⟩ := hl
  unfold lpsWords at hb
  refine ⟨by unfold lpsWords; omega, ?_, fun i hil => ?_⟩
  · rw [u32At_keep h (by omega)]; exact h0
  · rw [u32At_keep h (by omega)]; exact hi i hil

theorem CVAt.keep {ws ws' : List (BitVec 64)} {top top' : Nat} {w1 : BitVec 64} {ty : Nat} {cv : CValH}
    (hc : CVAt ws top w1 ty cv) (h : BlkKeep ws ws' top) (hle : top ≤ top') : CVAt ws' top' w1 ty cv :=
  ⟨hc.1, hc.2.1.keep h hle, hc.2.2⟩

theorem RulesAt.keep {ws ws' : List (BitVec 64)} {top : Nat} (h : BlkKeep ws ws' top) :
    ∀ {p : Nat} {rs : List RecRuleH}, p + 2 * rs.length ≤ top → RulesAt ws p rs → RulesAt ws' p rs
  | _, [], _, _ => trivial
  | p, ru :: rs, hb, ⟨h1, h2, h3, h4, h5⟩ => by
    simp only [List.length_cons] at hb
    refine ⟨by rw [h.2 _ (by omega)]; exact h1, h2, by rw [h.2 _ (by omega)]; exact h3, h4,
      RulesAt.keep h (by omega) h5⟩

theorem MemberAt.keep {ws ws' : List (BitVec 64)} {top top' p : Nat} {m : CInfoH} (hm : MemberAt ws top p m)
    (h : BlkKeep ws ws' top) (hle : top ≤ top') (hb : p + ciWords m ≤ top) : MemberAt ws' top' p m := by
  cases m with
  | indInfo cv caps =>
    simp only [ciWords] at hb
    obtain ⟨h0, hc, hcv, h3⟩ := hm
    refine ⟨by rw [h.2 _ (by omega)]; exact h0, hc, ?_, by rw [h.2 _ (by omega)]; exact h3⟩
    rw [h.2 _ (by omega), h.2 _ (by omega)]; exact hcv.keep h hle
  | ctorInfo cv nP nF T =>
    simp only [ciWords] at hb
    obtain ⟨h0, hcv, h2, h3, h4⟩ := hm
    refine ⟨by rw [h.2 _ (by omega)]; exact h0, ?_, by rw [h.2 _ (by omega)]; exact h2,
      by rw [h.2 _ (by omega)]; exact h3, h4⟩
    rw [h.2 _ (by omega), h.2 _ (by omega)]; exact hcv.keep h hle
  | recInfo cv major pre isK rules =>
    simp only [ciWords] at hb
    obtain ⟨h0, hcv, h2, h3, h4, hr⟩ := hm
    refine ⟨by rw [h.2 _ (by omega)]; exact h0, ?_, by rw [h.2 _ (by omega)]; exact h2,
      by rw [h.2 _ (by omega)]; exact h3, h4, hr.keep h (by omega)⟩
    rw [h.2 _ (by omega), h.2 _ (by omega)]; exact hcv.keep h hle
  | axiomInfo _ => exact hm.elim
  | defnInfo _ _ _ => exact hm.elim
  | thmInfo _ => exact hm.elim

theorem MembersAt.keep {ws ws' : List (BitVec 64)} {top top' : Nat} (h : BlkKeep ws ws' top) (hle : top ≤ top') :
    ∀ {p : Nat} {ms : List CInfoH}, p + membersWords ms ≤ top → MembersAt ws top p ms → MembersAt ws' top' p ms
  | _, [], _, _ => trivial
  | p, m :: ms, hb, ⟨h1, h2⟩ => by
    simp only [membersWords] at hb
    exact ⟨h1.keep h hle (by omega), MembersAt.keep h hle (by omega) h2⟩

theorem BlockAt.keep {ws ws' : List (BitVec 64)} {top top' o : Nat} {b : List CInfoH} (hb : BlockAt ws top o b)
    (h : BlkKeep ws ws' top) (hle : top ≤ top') : BlockAt ws' top' o b := by
  obtain ⟨nT, nC, nR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  exact ⟨nT, nC, nR, h1, h2, h3, h4, by rw [h.2 _ (by omega)]; exact h5, h6, by omega,
    h8.keep h hle (by omega)⟩

/-- **An earlier record keeps its decode** when BLOCK changes only at or above `top` and `top` grows. -/
theorem DeclAt.keep {ws ws' : List (BitVec 64)} {top top' : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH}
    (hd : DeclAt ws top w0 w1 w2 w3 r) (h : BlkKeep ws ws' top) (hle : top ≤ top') :
    DeclAt ws' top' w0 w1 w2 w3 r := by
  cases r with
  | axiomDecl cv => exact ⟨hd.1, hd.2.1.keep h hle, hd.2.2⟩
  | defnDecl cv v hh => exact ⟨hd.1, hd.2.1.keep h hle, hd.2.2⟩
  | thmDecl cv v => exact ⟨hd.1, hd.2.1.keep h hle, hd.2.2⟩
  | opaqueDecl cv v => exact ⟨hd.1, hd.2.1.keep h hle, hd.2.2⟩
  | quotDecl k cv => exact ⟨hd.1, hd.2.1.keep h hle, hd.2.2⟩
  | indDecl b nP =>
    obtain ⟨h0, h2, hb, h1⟩ := hd
    refine ⟨h0, h2, hb.keep h hle, ?_⟩
    revert h1
    cases firstType b with
    | some cv => exact fun h1 => ⟨h1.1, h1.2.keep h hle⟩
    | none => exact fun h1 => h1.keep h hle

/-! ## The push of one record -/

/-- DECL words with record `n` set to `w0 .. w3`. -/
def setRec (dw : List (BitVec 64)) (n : Nat) (w0 w1 w2 w3 : BitVec 64) : List (BitVec 64) :=
  (((dw.set (4 * n) w0).set (4 * n + 1) w1).set (4 * n + 2) w2).set (4 * n + 3) w3

theorem setRec_length (dw : List (BitVec 64)) (n : Nat) (w0 w1 w2 w3 : BitVec 64) :
    (setRec dw n w0 w1 w2 w3).length = dw.length := by
  simp [setRec]

theorem setRec_getD_old {dw : List (BitVec 64)} {n j : Nat} (w0 w1 w2 w3 : BitVec 64) (hj : j < 4 * n) :
    (setRec dw n w0 w1 w2 w3).getD j 0#64 = dw.getD j 0#64 := by
  simp only [setRec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

theorem setRec_getD_new {dw : List (BitVec 64)} {n : Nat} (w0 w1 w2 w3 : BitVec 64) (hn : 4 * n + 3 < dw.length) :
    (setRec dw n w0 w1 w2 w3).getD (4 * n) 0#64 = w0 ∧ (setRec dw n w0 w1 w2 w3).getD (4 * n + 1) 0#64 = w1 ∧
      (setRec dw n w0 w1 w2 w3).getD (4 * n + 2) 0#64 = w2 ∧
      (setRec dw n w0 w1 w2 w3).getD (4 * n + 3) 0#64 = w3 := by
  simp only [setRec, List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_self (by simp; omega)]; rfl

/-- **The push**: a record that decodes to `r` (BLOCK `ws'` with `top'`, which keep the earlier lists and
blocks), written at index `n`, gives the image of `ds.push r`. -/
theorem DeclsOK.push {ds : Array DeclH} {d : DeclImg} (h : DeclsOK ds d) (hn : d.n < d.cap)
    {ws' : List (BitVec 64)} {top' : Nat} (hk : BlkKeep d.bw ws' d.top) (htop : d.top ≤ top')
    (htop' : top' ≤ d.bcap) {w0 w1 w2 w3 : BitVec 64} {r : DeclH} (hr : DeclAt ws' top' w0 w1 w2 w3 r) :
    DeclsOK (ds.push r) { d with dw := setRec d.dw d.n w0 w1 w2 w3, n := d.n + 1, bw := ws', top := top' } where
  size := by simp only [Array.size_push, h.size]
  dlen := by simp only [setRec_length, h.dlen]
  nle := hn
  cap58 := h.cap58
  blen := by rw [hk.1, h.blen]
  tle := htop'
  bcap32 := h.bcap32
  recs := by
    intro k hk'
    simp only [Array.size_push] at hk'
    have hsz := h.size
    have hlen := h.dlen
    rcases Nat.lt_or_ge k ds.size with hlt | hge
    · simp only [RecAt, Array.getElem_push_lt hlt]
      rw [setRec_getD_old _ _ _ _ (by omega), setRec_getD_old _ _ _ _ (by omega),
        setRec_getD_old _ _ _ _ (by omega), setRec_getD_old _ _ _ _ (by omega)]
      exact (h.recs k hlt).keep hk htop
    · have hk2 : k = ds.size := by omega
      subst hk2
      simp only [RecAt, Array.getElem_push_eq]
      obtain ⟨e0, e1, e2, e3⟩ := setRec_getD_new (dw := d.dw) (n := d.n) w0 w1 w2 w3 (by omega)
      rw [← hsz, e0, e1, e2, e3]
      exact hr

end ConLecheX86.Prove.F1.Decl
