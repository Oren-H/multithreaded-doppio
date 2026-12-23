import ConLecheX86.M4b.IotaRead
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.TierKeep
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.TierPos
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg CRecAt CRecOK entOff)
open ConLecheX86.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.Prove.F11.Iota

variable (T : TierI)

/-! ## W_IB segments and the group's records -/

/-- The `k`-th u32 cell of a word list (little end first). -/
def segU32 (ws : List (BitVec 64)) (k : Nat) : Nat := ((ws.getD (k / 2) 0#64) >>> (32 * (k % 2))).toNat % 2 ^ 32

/-- The word of a W_IB segment at the address `a` (8-aligned, inside). -/
def segW (base : BitVec 64) (ws : List (BitVec 64)) (a : Nat) : Nat := (ws.getD ((a - base.toNat) / 8) 0#64).toNat

def SegList (base : BitVec 64) (ws : List (BitVec 64)) (a : Nat) (hs : List Nat) : Prop :=
  (hs ≠ [] → base.toNat ≤ a ∧ a % 4 = 0 ∧ a + 4 * hs.length ≤ base.toNat + 8 * ws.length) ∧
    ∀ j (hj : j < hs.length), segU32 ws ((a - base.toNat) / 4 + j) = hs[j]

/-- A record of `k` words at `R` inside the segment, 8-aligned. -/
def SegRec (base : BitVec 64) (ws : List (BitVec 64)) (R k : Nat) : Prop :=
  base.toNat ≤ R ∧ R % 8 = 0 ∧ R + 8 * k ≤ base.toNat + 8 * ws.length

/-- **The IotaRec record at `R`** (ib_iota_rec_of.s, 7 words): PRE, rP, MIN, NMIN, US, PAR, NPAR. -/
def IotaRecIn (base : BitVec 64) (ws : List (BitVec 64)) (R : Nat) (rr : IotaRec) : Prop :=
  SegRec base ws R 7 ∧ segW base ws (R + 8) = rr.pre.length ∧ SegList base ws (segW base ws R) rr.pre ∧
    segW base ws (R + 24) = rr.minors.length ∧ SegList base ws (segW base ws (R + 16)) rr.minors ∧
    segW base ws (R + 32) = rr.us ∧ segW base ws (R + 48) = rr.params.length ∧
    SegList base ws (segW base ws (R + 40)) rr.params

def PartsInG (base : BitVec 64) (ws : List (BitVec 64)) (pbase : BitVec 64) (pws : List (BitVec 64))
    (P : Nat) (p : IIotaParts) (pd : List Handle) : Prop :=
  SegRec base ws P 9 ∧ segW base ws (P + 8) = p.fieldDoms.length ∧
    SegList base ws (segW base ws P) p.fieldDoms ∧ segW base ws (P + 24) = p.idx.length ∧
    SegList base ws (segW base ws (P + 16)) p.idx ∧ segW base ws (P + 32) = p.us ∧
    segW base ws (P + 48) = p.params.length ∧ SegList pbase pws (segW base ws (P + 40)) p.params ∧
    segW base ws (P + 64) = pd.length ∧ SegList base ws (segW base ws (P + 56)) pd

/-- **The parts record at `P`** (ib_iota_parts_of.s, 9 words): FD, NFD, IDX, NIDX, US, PAR, NPAR, PD, NPD.
Every list in the one segment `base` / `ws`. The body is written out rather than `PartsInG base ws base ws`, so
that `unfold PartsIn` in a proof still shows the conjuncts: the two are the same term and `PartsIn_eq` is `rfl`,
and the ten places that read this form are untouched. -/
def PartsIn (base : BitVec 64) (ws : List (BitVec 64)) (P : Nat) (p : IIotaParts) (pd : List Handle) : Prop :=
  SegRec base ws P 9 ∧ segW base ws (P + 8) = p.fieldDoms.length ∧
    SegList base ws (segW base ws P) p.fieldDoms ∧ segW base ws (P + 24) = p.idx.length ∧
    SegList base ws (segW base ws (P + 16)) p.idx ∧ segW base ws (P + 32) = p.us ∧
    segW base ws (P + 48) = p.params.length ∧ SegList base ws (segW base ws (P + 40)) p.params ∧
    segW base ws (P + 64) = pd.length ∧ SegList base ws (segW base ws (P + 56)) pd

/-- `PartsIn` is `PartsInG` at one segment, by definition (for a proof that reads the conjuncts of either). -/
theorem PartsIn_eq (base : BitVec 64) (ws : List (BitVec 64)) (P : Nat) (p : IIotaParts) (pd : List Handle) :
    PartsIn base ws P p pd = PartsInG base ws base ws P p pd := rfl

def PartsOfIn (base : BitVec 64) (ws : List (BitVec 64)) (R : Nat) (rt : BitVec 64) (ws' : List (BitVec 64))
    (P : Nat) (p : IIotaParts) : Prop :=
  SegRec rt ws' P 9 ∧ segW rt ws' (P + 8) = p.fieldDoms.length ∧
    SegList rt ws' (segW rt ws' P) p.fieldDoms ∧ segW rt ws' (P + 24) = p.idx.length ∧
    SegList rt ws' (segW rt ws' (P + 16)) p.idx ∧ segW rt ws' (P + 32) = p.us ∧
    segW rt ws' (P + 40) = segW base ws (R + 40) ∧ segW rt ws' (P + 48) = p.params.length ∧
    segW rt ws' (P + 56) = 0 ∧ segW rt ws' (P + 64) = 0

theorem partsInG_of_partsOfIn {base rt : BitVec 64} {ws ws' : List (BitVec 64)} {R P : Nat}
    {p : IIotaParts} (h : PartsOfIn base ws R rt ws' P p)
    (hpar : SegList base ws (segW base ws (R + 40)) p.params) :
    PartsInG rt ws' base ws P p [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h8, ?_, ?_, ?_⟩
  · rw [h7]; exact hpar
  · rw [h10]; rfl
  · rw [h9]
    exact ⟨fun hne => absurd rfl hne, fun j hj => by simp at hj⟩

/-- `partsInG_of_partsOfIn` with `hpar` read off the caller's rule record. -/
theorem partsInG_of_partsOfIn_recIn {base rt : BitVec 64} {ws ws' : List (BitVec 64)} {R P : Nat}
    {p : IIotaParts} {rr : IotaRec} (h : PartsOfIn base ws R rt ws' P p)
    (hr : IotaRecIn base ws R rr) (hp : p.params = rr.params) :
    PartsInG rt ws' base ws P p [] :=
  partsInG_of_partsOfIn h (hp ▸ hr.2.2.2.2.2.2.2)

/-- **The records a function made in the room**: the bytes `[rt, rt')` as words, rounded to 8. -/
def RoomWords (rt rt' : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ⌜rt'.toNat = rt.toNat + 8 * ws.length⌝ ∗ (rt ↦₆₄* ws)

/-! ## The environment's image at an argument address -/

/-- What the environment's image says at a CREC address and at a rule's address. -/
structure CrecV where
  /-- the CREC at address `c` decodes to `ci` -/
  crec : T.V.Env → BitVec 64 → CInfoH → Prop
  /-- the rule `i` of the REC CREC `ci` at `c` (list base `rb`) is at address `a` and decodes to `rl` -/
  rule : T.V.Env → BitVec 64 → BitVec 64 → CInfoH → Nat → RecRuleH → Prop
  /-- the overlay entries `j0 .. j0 + |cs| - 1` hold the CRECs of `cs`, in push order -/
  ovl : T.V.Env → Nat → List CInfoH → Prop

/-! ## What the loop reads of the environment's image -/

/-- The read data of the overlay: the two state words' values, the entries' and the records' words, the rest of
the environment's cells. -/
structure OD where
  ob : BitVec 64
  rb : BitVec 64
  ows : List (BitVec 64)
  rws : List (BitVec 64)
  Q : SepProp

/-- The record word offset of overlay entry `j` (its word `2j + 1`, bits 32..63). -/
def OD.off (D : OD) (j : Nat) : Nat := (D.ows.getD (2 * j + 1) 0#64).toNat / 2 ^ 32

/-- A constant is a recursor. -/
def isRec : CInfoH → Prop
  | .recInfo .. => True
  | _ => False

/-- **The read data stands for the overlay entries `j0 .. j0 + |cs| - 1`** at the image `en` of the state block
`S`: the cells, their access, the bounds, and per entry the CREC at `rb + 8 off`, its kind byte, rule count, rules. -/
def ODOK [XHost] (CV : CrecV T) (S B : BitVec 64) (en : T.V.Env) (j0 : Nat) (cs : List CInfoH) (D : OD) : Prop :=
  T.V.envCells S B en = ((((S + 1392#64) ↦₆₄ D.rb) ∗ ((S + 1400#64) ↦₆₄ D.ob)) ∗
    ((D.ob ↦₆₄* D.ows) ∗ (D.rb ↦₆₄* D.rws))) ∗ D.Q ∧
  RdOK D.ob (8 * D.ows.length) ∧ RdOK D.rb (8 * D.rws.length) ∧
  D.ob.toNat + 8 * D.ows.length ≤ 2 ^ 64 ∧ D.rb.toNat + 8 * D.rws.length ≤ 2 ^ 64 ∧
  (0 < cs.length → 2 * (j0 + cs.length) ≤ D.ows.length) ∧
  ∀ j (hj : j < cs.length), D.off (j0 + j) + 5 ≤ D.rws.length ∧
    CV.crec en (D.rb + BitVec.ofNat 64 (8 * D.off (j0 + j))) cs[j] ∧
    ((D.rws.getD (D.off (j0 + j)) 0#64).toNat % 256 = 6 ↔ isRec cs[j]) ∧
    ∀ cv mI rP k rules, cs[j] = .recInfo cv mI rP k rules →
      (D.rws.getD (D.off (j0 + j) + 4) 0#64).toNat % 2 ^ 32 = rules.length ∧
      ∀ i (hi : i < rules.length),
        CV.rule en (D.rb + BitVec.ofNat 64 (8 * D.off (j0 + j))) D.rb (.recInfo cv mI rP k rules) i rules[i]

def OvlRead [XHost] (CV : CrecV T) : Prop :=
  ∀ S B en j0 cs, (∃ fe st im, T.V.envOK fe st im en) → CV.ovl en j0 cs → T.V.envAcc S B en →
    ∃ D : OD, ODOK T CV S B en j0 cs D

/-- The CREC area with list base `cb`: ENV (`eb`, `ews`, `et`) or the overlay record area (`rb`, `rws`, `rt`). -/
def Area (e : EnvImg) (cb : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) : Prop :=
  (cb = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (cb = e.rb ∧ ws = e.rws ∧ lim = e.rt)

/-- The rules of a REC (none for another kind). -/
def recRules : CInfoH → List RecRuleH
  | .recInfo _ _ _ _ rules => rules
  | _ => []

/-- **The rule `i` of the REC CREC at `r`** (list base `rb`), at address `rla` (what the code computes:
`leaq (%rbp,%rax,8)` of the CREC's rules offset c4.hi, then `+ 16 i`). -/
def RuleSlot (e : EnvImg) (r rb : BitVec 64) (ci : CInfoH) (i : Nat) (rl : RecRuleH) (rla : BitVec 64) : Prop :=
  ∃ ws lim o, Area e rb ws lim ∧ r = rb + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o ci ∧
    (∃ cv mI rP k rules, ci = .recInfo cv mI rP k rules) ∧ (recRules ci)[i]? = some rl ∧
    rla = rb + BitVec.ofNat 64 (8 * (fld (ws.getD (o + 4) 0) 32 32 + 2 * i))

variable [XHost]

/-- **`CrecV` at the image** (`OvlRead T (crecV T L)` follows from `EnvRep`'s `ovl` and `EnvCells`): a CREC as
`env_find` leaves it; a rule by `RuleSlot`; the overlay entries `j0 ..` by their records. -/
def crecV (L : EnvLink T.V) : CrecV T where
  crec en c ci := ∃ rb, CRecAt (L.img en) ci c rb
  rule en r rb ci i rl := ∃ rla, RuleSlot (L.img en) r rb ci i rl rla
  ovl en j0 cs := j0 + cs.length ≤ (L.img en).n ∧
    ∀ j (hj : j < cs.length), CRecOK (L.img en).rws (L.img en).rt (entOff (L.img en) (j0 + j)) cs[j]

/-- `ib_lvl_eq(rdi a, rsi b)` and the model's fuel `F`. -/
structure LE where
  a : Handle
  b : Handle
  F : Nat

/-- Two live expression handles, zero-extended, and enough fuel for `a`'s depth. -/
def LE.regs (σ : RState) (x : LE) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b ∧
    @LT.lt Nat instLTNat x.a (3 * x.F)

/-- `ib_ann_ident(rdi n, rsi arity)`. -/
structure AI where
  n : Handle
  ar : Nat

/-- A name handle (zero-extended) and the arity (the whole `rsi`). -/
def AI.regs (σ : RState) (x : AI) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.ar ∧ (σ.store.decodeN x.n).isSome

/-- `ib_ann_eq(rdi s, rsi c)` and the model's fuel `F`. -/
structure AE where
  s : Handle
  c : Handle
  F : Nat

/-- Two live expression handles, zero-extended, and enough fuel for `c`'s depth. -/
def AE.regs (σ : RState) (x : AE) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.s ∧ t.regs.rsi.toBitVec.toNat = x.c ∧ LiveE σ.store x.s ∧ LiveE σ.store x.c ∧
    @LT.lt Nat instLTNat x.c (3 * x.F)

section Knot

variable (V : KView) [I : IndCtx RState]

/-- The signature of `ib_lvl_eq`. -/
abbrev sigLE : KSig LE Bool := { regs := LE.regs, res := resB }

def lvlEqC (n : Nat) : Contract (KArgs V LE) :=
  rmC V sigLE (fun x _ _ => (lvlEq x.F x.a x.b : AM RState Bool)) n

def HNames : Prop :=
  ∀ fe st hs, V.hOK fe st hs → st.WF → hs.length = 4096 ∧ ∀ σ : RState, IndCtx.store σ = st →
    (topName "optParam" : AM RState Handle) σ = .ok ((hs.getD 61 0#32).toNat, σ) ∧
    (topName "autoParam" : AM RState Handle) σ = .ok ((hs.getD 62 0#32).toNat, σ) ∧
    (topName "outParam" : AM RState Handle) σ = .ok ((hs.getD 63 0#32).toNat, σ) ∧
    (topName "semiOutParam" : AM RState Handle) σ = .ok ((hs.getD 64 0#32).toNat, σ)

/-- The signature of `ib_ann_ident`. -/
abbrev sigAI (nd : Nat) : KSig AI Bool := { regs := AI.regs, res := resB, need := nd }

/-- **`ib_ann_ident`** at rank `n`: M4b's `annIdent fe n arity` at the instance `I`. -/
def annIdentC (nd n : Nat) : Contract (KArgs V AI) :=
  rmC V (sigAI nd) (fun x fe _ => (annIdent fe x.n x.ar : AM RState Bool)) n

/-- The signature of `ib_ann_eq`. -/
abbrev sigAE (nd : Nat) : KSig AE Bool := { regs := AE.regs, res := resB, need := 32 + nd }

/-- **`ib_ann_eq`** at rank `n`: M4b's `annEq fe F s c` at the instance `I`, `c < 3F`. -/
def annEqC (nd n : Nat) : Contract (KArgs V AE) :=
  rmC V (sigAE nd) (fun x fe _ => (annEq fe x.F x.s x.c : AM RState Bool)) n

end Knot

/-! ## `ib_list_lvl_eq`, `ib_list_ann_eq` (ib_iota_parts_rel.s) -/

/-- `(rdi pa, rsi na, rdx pb, rcx nb)`: two u32 lists in a W_IB segment. -/
structure LL where
  base : BitVec 64
  ws : List (BitVec 64)
  pa : Nat
  pb : Nat
  as : List Handle
  bs : List Handle

/-- The registers and the lists. `live` says what each handle is (a level / an expression of the store). -/
def LL.regs (live : Store → Handle → Prop) (σ : RState) (x : LL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.as.length ∧
    t.regs.rdx.toBitVec.toNat = x.pb ∧ t.regs.rcx.toBitVec.toNat = x.bs.length ∧
    SegList x.base x.ws x.pa x.as ∧ SegList x.base x.ws x.pb x.bs ∧
    (∀ h ∈ x.as, live σ.store h) ∧ ∀ h ∈ x.bs, live σ.store h

def sigLL (live : Store → Handle → Prop) (nd : Nat) : ISig LL Bool where
  regs := LL.regs live
  res := resB
  xcells x := x.base ↦₆₄* x.ws
  xacc x := RdOK x.base (8 * x.ws.length)
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 48 + nd

/-- **`ib_list_lvl_eq`**: M4b `listLvlEq as bs`; the room given back. -/
def listLvlEqC (nd : Nat) : Contract (IArgs T LL) :=
  ibKW T (sigLL (fun st h => (st.decodeL h).isSome) nd) (fun x _ => @listLvlEq RState T.I x.as x.bs)
    (fun _ => True)

/-- **`ib_list_ann_eq`**: M4b `listAnnEq fe as bs`; the room given back. -/
def listAnnEqC (nd : Nat) : Contract (IArgs T LL) :=
  ibKW T (sigLL LiveE nd) (fun x fe => @listAnnEq RState T.I fe x.as x.bs) (fun _ => True)

/-! ## `ib_iota_parts_rel` -/

structure PR where
  r : BitVec 64
  rla : BitVec 64
  base : BitVec 64
  ws : List (BitVec 64)
  pbase : BitVec 64
  pws : List (BitVec 64)
  Q' : Nat
  Q : Nat
  cnP : Nat
  ci : CInfoH
  rl : RecRuleH
  p' : IIotaParts
  p : IIotaParts
  pd : List Handle

def PR.regsA (σ : RState) (x : PR) (t : MachineData) : Prop :=
  (t.regs.rdi.toBitVec = x.r ∧ t.regs.rsi.toBitVec = x.rla ∧ t.regs.rdx.toBitVec.toNat = x.Q' ∧
    t.regs.rcx.toBitVec.toNat = x.Q ∧ t.regs.r8.toBitVec.toNat = x.cnP ∧ x.cnP < 2 ^ 32 ∧
    PartsInG x.base x.ws x.pbase x.pws x.Q' x.p' [] ∧ PartsIn x.base x.ws x.Q x.p x.pd) ∧
  (x.base.toNat % 8 = 0 ∧ x.ws.length ≤ 2 ^ 32) ∧ (x.pbase.toNat % 8 = 0 ∧ x.pws.length ≤ 2 ^ 32) ∧
  ((∀ h ∈ x.p'.fieldDoms, LiveE σ.store h) ∧ (∀ h ∈ x.p.fieldDoms, LiveE σ.store h) ∧
    (∀ h ∈ x.pd, LiveE σ.store h)) ∧
  (x.p'.us < 2 ^ 32 ∧ x.p.us < 2 ^ 32) ∧ LiveE σ.store x.ci.cv.type

def sigPR (nd : Nat) : ISig PR Bool where
  regs := PR.regsA
  res := resB
  xcells x := (x.base ↦₆₄* x.ws) ∗ (x.pbase ↦₆₄* x.pws)
  xacc x := RdOK x.base (8 * x.ws.length) ∧ RdOK x.pbase (8 * x.pws.length)
  out _ _ _ rt rt' := memRegion rt (rt'.toNat - rt.toNat)
  need := 48 + nd

/-- **`ib_iota_parts_rel`**: M4b `iotaPartsRel fe cnP cv rl p' p pd`, `cv` the REC CREC's
constant value; `ib_strip_pis`' list left in the room (dead). -/
def iotaPartsRelC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T PR) :=
  ibKW T (sigPR nd) (fun x fe => @iotaPartsRel RState T.I fe x.cnP x.ci.cv x.rl x.p' x.p x.pd)
    (fun a => ∃ rb i, RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)

/-! ## `ib_minors_from`, `ib_pi_tele` -/

/-- `(rdi P, rsi n, rdx mot)`: the prefix domains (a u32 list) and the motive's position. -/
structure MF where
  base : BitVec 64
  ws : List (BitVec 64)
  P : Nat
  pre : List Handle
  mot : Nat

/-- The first form, without the three facts the text needs; `sigMF` is it with them. -/
def sigMF0 (nd : Nat) : ISig MF (List Nat) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.P ∧ t.regs.rsi.toBitVec.toNat = x.pre.length ∧
    t.regs.rdx.toBitVec.toNat = x.mot ∧ SegList x.base x.ws x.P x.pre ∧ ∀ h ∈ x.pre, LiveE σ.store h
  res v _ s := s.regs.rdx.toBitVec.toNat = v.length
  xcells x := x.base ↦₆₄* x.ws
  xacc x := RdOK x.base (8 * x.ws.length)
  out x v s rt rt' := ∃∗ ws : List (BitVec 64),
    ⌜s.regs.rax.toBitVec = rt ∧ ws.length = (x.pre.length + 1) / 2 ∧ SegList rt ws rt.toNat v⌝ ∗ RoomWords rt rt' ws
  need := 48 + nd

/-- The two argument facts the text needs beyond `sigMF0`'s: the code reads the u32 at
`P + 4q`, so a nonempty prefix sits at a multiple of 4 from the base; `q` is kept in a u32. -/
def MFExtra (x : MF) : Prop := (x.pre ≠ [] → (x.P - x.base.toNat) % 4 = 0) ∧ x.pre.length < 2 ^ 32

/-- `ib_minors_from`'s arguments: `sigMF0` with `MFExtra`, and the need `64 + nd`
(the frame is 56 bytes and the calls are made below it). -/
def sigMF (nd : Nat) : ISig MF (List Nat) :=
  { sigMF0 nd with
    regs := fun σ x t => (sigMF0 nd).regs σ x t ∧ MFExtra x
    need := 64 + nd }

/-- **`ib_minors_from`**: M4b `minorsFrom pre mot 0`: the positions at `rax` (= the old top),
`rdx` of them; the room grown by `round8 (4 n)`. -/
def minorsFromC (nd : Nat) : Contract (IArgs T MF) :=
  ibKW T (sigMF nd) (fun x _ => @minorsFrom RState T.I x.pre x.mot 0) (fun _ => True)

/-- `ib_pi_tele(rdi e) → rax t, rdx body`. -/
structure PT where
  e : Handle

def sigPT : ISig PT (Nat × Handle) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e
  res v σ' s := s.regs.rax.toBitVec.toNat = v.1 ∧ s.regs.rdx.toBitVec.toNat = v.2 ∧ LiveE σ'.store v.2
  out _ _ _ rt rt' := ⌜rt' = rt⌝

/-- **`ib_pi_tele`**: M4b `piTele coreWalkFuel e`; a leaf, nothing written. -/
def piTeleC : Contract (IArgs T PT) :=
  ibKW T sigPT (fun x _ => @piTele RState T.I coreWalkFuel x.e) (fun _ => True)

/-! ## `ib_iota_rec_of` -/

/-- `ib_iota_rec_of(rdi c)`: the REC CREC. -/
structure IR where
  c : BitVec 64
  ci : CInfoH

/-- The recursor's fields (`recInfo cv mI rP _ _`; any other kind: none). -/
def IR.mI : CInfoH → Nat
  | .recInfo _ mI _ _ _ => mI
  | _ => 0

def IR.rP : CInfoH → Nat
  | .recInfo _ _ rP _ _ => rP
  | _ => 0

def sigIR (nd : Nat) : ISig IR (Option IotaRec) where
  regs _ x t := t.regs.rdi.toBitVec = x.c
  res v _ s := (s.regs.rax.toBitVec = 0#64 ↔ v = none)
  out _ v s rt rt' := match v with
    | none => ⌜rt' = rt⌝
    | some rr => ∃∗ ws : List (BitVec 64), ⌜IotaRecIn rt ws s.regs.rax.toBitVec.toNat rr⌝ ∗ RoomWords rt rt' ws
  need := 80 + nd

def iotaRecOfC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T IR) :=
  ibKW T (sigIR nd) (fun x _ => @iotaRecOf RState T.I x.ci.cv (IR.mI x.ci) (IR.rP x.ci))
    (fun a => (∃ rb, CRecAt (L.img a.x.env) a.a.ci a.a.c rb) ∧ (∃ cv mI rP k rs, a.a.ci = .recInfo cv mI rP k rs) ∧
      0 < a.rt.toNat ∧ LiveE a.σ.store a.a.ci.cv.type)

/-! ## `ib_iota_parts_of`, `ib_iota_parts_at` -/

/-- `ib_iota_parts_of(rdi R, rsi rP, rdx nIdx, rcx i, r8 nF)`: the IotaRec record and the rule. -/
structure PO where
  base : BitVec 64
  ws : List (BitVec 64)
  R : Nat
  rr : IotaRec
  rP : Nat
  nIdx : Nat
  i : Nat
  rl : RecRuleH

def sigPO (nd : Nat) : ISig PO (Option IIotaParts) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.R ∧ t.regs.rsi.toBitVec.toNat = x.rP ∧
    t.regs.rdx.toBitVec.toNat = x.nIdx ∧ t.regs.rcx.toBitVec.toNat = x.i ∧
    t.regs.r8.toBitVec.toNat = x.rl.nfields ∧ x.rl.nfields < 2 ^ 32 ∧ IotaRecIn x.base x.ws x.R x.rr ∧
    (∀ q ∈ x.rr.minors, q < x.rr.pre.length ∧ q ≤ x.rP) ∧ (∀ d ∈ x.rr.pre, LiveE σ.store d) ∧
    x.base.toNat % 8 = 0 ∧ x.base.toNat + 8 * x.ws.length ≤ 2 ^ 64
  res v σ' s := (s.regs.rax.toBitVec = 0#64 ↔ v = none) ∧
    ∀ p, v = some p → (∀ h ∈ p.fieldDoms, LiveE σ'.store h) ∧ (∀ h ∈ p.idx, LiveE σ'.store h)
  xcells x := x.base ↦₆₄* x.ws
  xacc x := RdOK x.base (8 * x.ws.length)
  out x v s rt rt' := match v with
    | none => ⌜rt' = rt⌝
    | some p => ∃∗ ws' : List (BitVec 64),
        ⌜PartsOfIn x.base x.ws x.R rt ws' s.regs.rax.toBitVec.toNat p⌝ ∗ RoomWords rt rt' ws'
  need := 80 + nd

/-- **`ib_iota_parts_of`**: M4b `iotaPartsOfAt rr rP nIdx i rl`; the room's top is not 0. -/
def iotaPartsOfC (nd : Nat) : Contract (IArgs T PO) :=
  ibKW T (sigPO nd) (fun x _ => @iotaPartsOfAt RState T.I x.rr x.rP x.nIdx x.i x.rl) (fun a => 0 < a.rt.toNat)

/-- `ib_iota_parts_at(rdi cj, rsi cb, rdx r, rcx rl, r8 rb)`: the CTOR CREC, the REC CREC, the rule. -/
structure PA where
  cj : BitVec 64
  cb : BitVec 64
  r : BitVec 64
  rla : BitVec 64
  rb : BitVec 64
  cij : CInfoH
  ci : CInfoH
  i : Nat
  rl : RecRuleH

def PA.cnP : CInfoH → Nat
  | .ctorInfo _ np _ _ => np
  | _ => 0

def sigPA (nd : Nat) : ISig PA (Option (IIotaParts × List Handle)) where
  regs _ x t := t.regs.rdi.toBitVec = x.cj ∧ t.regs.rsi.toBitVec = x.cb ∧ t.regs.rdx.toBitVec = x.r ∧
    t.regs.rcx.toBitVec = x.rla ∧ t.regs.r8.toBitVec = x.rb
  res v σ' s := (s.regs.rax.toBitVec = 0#64 ↔ v = none) ∧
    ∀ p pd, v = some (p, pd) → (∀ h ∈ p.fieldDoms, LiveE σ'.store h) ∧ (∀ h ∈ pd, LiveE σ'.store h) ∧
      p.us < 2 ^ 32
  out _ v s rt rt' := match v with
    | none => memRegion rt (rt'.toNat - rt.toNat)
    | some (p, pd) => ∃∗ ws : List (BitVec 64), ⌜PartsIn rt ws s.regs.rax.toBitVec.toNat p pd⌝ ∗
        RoomWords rt rt' ws
  need := nd

/-- **The data `ib_iota_parts_at` hands its callees are live**: the
constructor's type a live expression node, its level-parameter names decode, the rule's fire data decode. The caller (`ib_rule_reads`) owes it at its call. -/
def PALive (st : Store) (cij : CInfoH) (rl : RecRuleH) : Prop :=
  LiveE st cij.cv.type ∧ (∀ n ∈ cij.cv.lps, (st.decodeN n).isSome) ∧ ConLecheX86.Prove.F7.FireLive st rl.fire

def iotaPartsAtL (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T PA) :=
  ibKW T (sigPA nd)
    (fun x _ => @iotaPartsAt RState T.I x.cij.cv (PA.cnP x.cij) (IR.mI x.ci) (IR.rP x.ci) x.rl)
    (fun a => (CRecAt (L.img a.x.env) a.a.cij a.a.cj a.a.cb ∧ (∃ cv np nf ind, a.a.cij = .ctorInfo cv np nf ind) ∧
      RuleSlot (L.img a.x.env) a.a.r a.a.rb a.a.ci a.a.i a.a.rl a.a.rla) ∧ PALive a.σ.store a.a.cij a.a.rl ∧
      0 < a.rt.toNat)

/-! ## `ib_rule_reads`, `ib_block_reads` -/

/-- `ib_rule_reads(rdi r, rsi rb, rdx R, rcx i)`: the REC CREC, its list base, the IotaRec record or 0, the rule. -/
structure RR where
  r : BitVec 64
  rb : BitVec 64
  base : BitVec 64
  ws : List (BitVec 64)
  R : Nat
  rr : Option IotaRec
  ci : CInfoH
  i : Nat
  rl : RecRuleH

def sigRR (nd : Nat) : ISig RR Bool where
  regs σ x t := t.regs.rdi.toBitVec = x.r ∧ t.regs.rsi.toBitVec = x.rb ∧ t.regs.rdx.toBitVec.toNat = x.R ∧
    t.regs.rcx.toBitVec.toNat = x.i ∧
    (match x.rr with | none => x.R = 0 | some r => x.R ≠ 0 ∧ IotaRecIn x.base x.ws x.R r ∧ r.us < 2 ^ 32) ∧
    ∃ v, σ.store.node? x.rl.ctor = some (.n v)
  res := resB
  xcells x := x.base ↦₆₄* x.ws
  xacc x := RdOK x.base (8 * x.ws.length)
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := nd

def ruleReadsC (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T RR) :=
  ibKW T (sigRR nd)
    (fun x fe => @ruleReads RState T.I fe x.ci.cv x.rr (IR.mI x.ci) (IR.rP x.ci) x.i x.rl)
    (fun a => (∃ rla, RuleSlot (L.img a.x.env) a.a.r a.a.rb a.a.ci a.a.i a.a.rl rla) ∧ 0 < a.rt.toNat ∧
      (∀ r0, a.a.rr = some r0 → (∀ q ∈ r0.minors, q < r0.pre.length ∧ q ≤ IR.rP a.a.ci) ∧
        ∀ d ∈ r0.pre, LiveE a.σ.store d) ∧
      a.a.base.toNat % 8 = 0 ∧ a.a.base.toNat + 8 * a.a.ws.length ≤ 2 ^ 64 ∧
      RbSize T a ∧
      a.a.ws.length ≤ 2 ^ 32 ∧
      (∀ cij c b, a.fe.findV a.σ.store a.a.rl.ctor = some cij →
        CRecAt (L.img a.x.env) cij c b → PALive a.σ.store cij a.a.rl) ∧
      LiveE a.σ.store a.a.ci.cv.type)

/-- `ib_block_reads(rdi j0, rsi n)`: the overlay entries `j0 .. j0 + n - 1`. -/
structure BR where
  j0 : Nat
  cs : List CInfoH

def sigBR (nd : Nat) : ISig BR Bool where
  regs _ x t := t.regs.rdi.toBitVec.toNat = x.j0 ∧ t.regs.rsi.toBitVec.toNat = x.cs.length
  res := resB
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 64 + nd

/-- **`ib_block_reads`**: M4b `recsRead fe cs` over the constants on the overlay (a
non-recursor reads trivially: `recReads`' last arm), at the view of the call (`blockReadsAt`'s `feR`); the room's
top is not 0 (`ib_iota_rec_of` answers it). -/
def blockReadsC (CV : CrecV T) (nd : Nat) : Contract (IArgs T BR) :=
  ibKW T (sigBR nd) (fun x fe => @recsRead RState T.I fe x.cs)
    (fun a => CV.ovl a.x.env a.a.j0 a.a.cs ∧ 0 < a.rt.toNat ∧
      (∀ c ∈ a.a.cs, ∀ rl ∈ recRules c, ∃ v, a.σ.store.node? rl.ctor = some (.n v)) ∧
      (∀ c ∈ a.a.cs, LiveE a.σ.store c.cv.type) ∧
      RbSize T a ∧
      ∀ c ∈ a.a.cs, ∀ rl ∈ recRules c, ∀ cij cc, a.fe.findV a.σ.store rl.ctor = some cij →
        CV.crec a.x.env cc cij → PALive a.σ.store cij rl)

end ConLecheX86.Prove.F11.Iota
