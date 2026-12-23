import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.Env.Frame
import ConLecheX86Text.F11Crec1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)

namespace ConLecheX86.Prove.F11.Blk

/-! ## The descriptor's sources -/

/-- **A run of words `ws` at `A`** in the memory the maker reads: BLOCK (from a word of it), a read-only chunk, or
one of the caller's word records (from a word of it). -/
def RunIn (b : Blk) (R : RO) (W : WR) (A : BitVec 64) (ws : List (BitVec 64)) : Prop :=
  (∃ l, A = b.bb + BitVec.ofNat 64 (8 * l) ∧ l + ws.length ≤ b.bw.length ∧ ws = (b.bw.drop l).take ws.length) ∨
    InRO R A ws ∨
    ∃ c ∈ W, ∃ o : Nat, A = c.1 + BitVec.ofNat 64 (8 * o) ∧ o + ws.length ≤ c.2.length ∧
      ws = (c.2.drop o).take ws.length

def TableIn (b : Blk) (R : RO) (W : WR) (T : BitVec 64) (c : CInfoH) (t : ProjTableH) : Prop :=
  ∃ tw, RunIn b R W T tw ∧ tw.length = tableWords t.numFields ∧
    fld (tw.getD 0 0#64) 0 32 = t.ctor ∧ fld (tw.getD 0 0#64) 32 32 = t.numFields ∧
    fld (tw.getD 1 0#64) 0 32 = t.numParams ∧ t.bodies.size = t.numFields ∧
    (∀ i (hi : i < t.bodies.size), ConLecheX86.Prove.Env.u32At tw 2 i = t.bodies[i]) ∧
    t.structName = c.cv.name ∧ t.levelParams = c.cv.lps

/-- **The rule pairs at `A`** (BLOCK's RULE_WORDS form): rule `i` = word `2i` (`ctor | nfields`), word `2i + 1` low
(`rhs`; its high half is not read). -/
def RulesIn (b : Blk) (R : RO) (W : WR) (A : BitVec 64) (rules : List RecRuleH) : Prop :=
  ∃ rw, RunIn b R W A rw ∧ rw.length = 2 * rules.length ∧
    ∀ i (hi : i < rules.length), fld (rw.getD (2 * i) 0#64) 0 32 = rules[i].ctor ∧
      fld (rw.getD (2 * i) 0#64) 32 32 = rules[i].nfields ∧ fld (rw.getD (2 * i + 1) 0#64) 0 32 = rules[i].rhs

/-- **ONE fire record at `F`** in CREC form (`ib_rec_fire`'s): word 0 = kind (byte 0: 2 `.levels`, 1 `.nested`) |
`nlev << 32`, the levels as u32 from word 1, for `.nested` the counted pin list after them. `.plain` has no
record. -/
def FireIn (b : Blk) (R : RO) (W : WR) (F : BitVec 64) : RecRuleFireH → Prop
  | .plain => False
  | .levels lvls => ∃ fw, RunIn b R W F fw ∧ fw.length = 1 + (lvls.length + 1) / 2 ∧
      fld (fw.getD 0 0#64) 0 8 = 2 ∧ fld (fw.getD 0 0#64) 32 32 = lvls.length ∧
      ∀ i (hi : i < lvls.length), ConLecheX86.Prove.Env.u32At fw 1 i = lvls[i]
  | .nested lvls pins => ∃ fw, RunIn b R W F fw ∧
      fw.length = 1 + (lvls.length + 1) / 2 + listWords pins.length ∧
      fld (fw.getD 0 0#64) 0 8 = 1 ∧ fld (fw.getD 0 0#64) 32 32 = lvls.length ∧
      (∀ i (hi : i < lvls.length), ConLecheX86.Prove.Env.u32At fw 1 i = lvls[i]) ∧
      ListAt fw fw.length (1 + (lvls.length + 1) / 2) pins

def DescAtG (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) : CInfoH → Prop
  | .indInfo cv caps => dw.length = 8 ∧
      (dw.getD 0 0#64).toNat = 4 + 2 ^ 16 * caps.eta.toNat + 2 ^ 17 * caps.neverZero.toNat + indFlagBits caps.flags ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = caps.nparams + 2 ^ 32 * caps.nIdx ∧ caps.nparams < 2 ^ 32 ∧ caps.nIdx < 2 ^ 32 ∧
      ListIn b R W (dw.getD 4 0#64) caps.all ∧ ListIn b R W (dw.getD 5 0#64) caps.ctors
  | .ctorInfo cv nP nF T => dw.length = 8 ∧ dw.getD 0 0#64 = 5#64 ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = nP + 2 ^ 32 * nF ∧ nP < 2 ^ 32 ∧ nF < 2 ^ 32 ∧ fld (dw.getD 4 0#64) 0 32 = T
  | .recInfo cv mI rP isK rules => dw.length = 8 ∧ (dw.getD 0 0#64).toNat = 6 + 2 ^ 8 * isK.toNat ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = mI + 2 ^ 32 * rP ∧ mI < 2 ^ 32 ∧ rP < 2 ^ 32 ∧
      fld (dw.getD 5 0#64) 0 32 = rules.length ∧ (0 < rules.length → RulesIn b R W (dw.getD 4 0#64) rules) ∧
      ((dw.getD 6 0#64 = 0#64 ∧ ∀ rl ∈ rules, rl.fire = .plain) ∨
        (∃ f, dw.getD 6 0#64 ≠ 0#64 ∧ FireIn b R W (dw.getD 6 0#64) f ∧ ∀ rl ∈ rules, rl.fire = f))
  | _ => False

/-- **The descriptor at area 1**: the general one, and the table: an IND's word 6 is 0 (`tb = none`) or the address
of `c`'s table `t` (`tb = some t`); every other kind has no table. -/
def DescAtE (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) (tb : Option ProjTableH) (c : CInfoH) : Prop :=
  DescAtG b R W dw c ∧
    match c, tb with
    | .indInfo _ _, none => dw.getD 6 0#64 = 0#64
    | .indInfo _ _, some t => dw.getD 6 0#64 ≠ 0#64 ∧ TableIn b R W (dw.getD 6 0#64) c t
    | _, none => True
    | _, some _ => False

def FireE (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) (fv : RecRuleFireH) : CInfoH → Prop
  | .recInfo _ _ _ _ rules =>
      ((dw.getD 6 0#64 = 0#64 ∧ fv = .plain) ∨ (dw.getD 6 0#64 ≠ 0#64 ∧ FireIn b R W (dw.getD 6 0#64) fv)) ∧
        ∀ rl ∈ rules, rl.fire = fv
  | _ => True

/-- `DescAtG`'s REC disjunct names a fire: the fire `FireE` holds of, when there is one (`.plain` otherwise). -/
noncomputable def fireOf (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) (c : CInfoH) : RecRuleFireH :=
  open Classical in if h : ∃ f, FireE b R W dw f c then h.choose else .plain

theorem fireE_fireOf {b : Blk} {R : RO} {W : WR} {dw : List (BitVec 64)} {c : CInfoH}
    (h : ∃ f, FireE b R W dw f c) : FireE b R W dw (fireOf b R W dw c) c := by
  unfold fireOf
  rw [dif_pos h]
  exact h.choose_spec

/-- Every descriptor in `DescAtG` form names a fire (`FireE` at `fireOf`). -/
theorem fireE_of_descG {b : Blk} {R : RO} {W : WR} {dw : List (BitVec 64)} {c : CInfoH}
    (h : DescAtG b R W dw c) : FireE b R W dw (fireOf b R W dw c) c := by
  apply fireE_fireOf
  cases c with
  | recInfo cv mI rP isK rules =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hF⟩ := h
    rcases hF with ⟨h6, hall⟩ | ⟨f, h6, hFi, hall⟩
    · exact ⟨.plain, Or.inl ⟨h6, rfl⟩, hall⟩
    · exact ⟨f, Or.inr ⟨h6, hFi⟩, hall⟩
  | _ => exact ⟨.plain, trivial⟩

/-! ## Area 0 -/

section Area0

variable [XHost]

@[reducible] def envTier (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) : TierI :=
  ⟨KView.withEnv W, K, I, hI, hN⟩

def CR0 (e : EnvImg) (rec : BitVec 64) (c : CInfoH) : Prop :=
  ∃ o, rec = e.rb + BitVec.ofNat 64 (8 * o) ∧ CRecOK e.rws e.rt o c

/-- The overlay record area's size in words: R0 `C_OVLREC` (201326592 bytes) / 8. -/
def cOvlRecW : Nat := 25165824

def Area0Facts (e : EnvImg) (b : Blk) : Prop := e.rws.length = cOvlRecW ∧ b.top ≤ b.bw.length

/-- The signature of the area-0 form over a descriptor predicate `Dsc`. -/
def cmSig (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop) (nd : Nat) : ISig CmA Unit where
  regs σ x t := (t.regs.rdi.toBitVec.setWidth 32).toNat = 0 ∧ t.regs.rsi.toBitVec = x.D ∧
    Dsc x.b x.R x.W x.dw x.c ∧ CInfoLive σ.store x.c
  res _ _ _ := True
  xcells x := (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ ROCells x.R ∗ WRCells x.W
  xacc x := RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := nd

/-- The area-0 form over `Dsc`, with `Area0Facts` added to its entry facts. -/
def cm0 (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) (Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop)
    (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  { ibXC (envTier W K I hI hN) (cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => CR0 x'.env s.regs.rax.toBitVec a.a.c) with
    args := fun a t => (ibXC (envTier W K I hI hN) (cmSig Dsc nd) (fun _ _ => pure ())
      (fun a _ s x' => CR0 x'.env s.regs.rax.toBitVec a.a.c)).args a t ∧ Area0Facts a.x.env a.a.b }

/-- **`ib_crec_make(edi 0, rsi D) → rax` in the F11 form, GENERAL descriptor** (`ib_install`'s, REC with rules and
one fire, IND's word 6 free): the form of the area-0 proof. -/
abbrev crecMakeGIC (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  cm0 W K I hI hN DescAtG nd

abbrev crecMake0IC (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)) (nd : Nat) : Contract (IArgs (envTier W K I hI hN) CmA) :=
  cm0 W K I hI hN DescAt nd

end Area0

/-- The ENV image's geometry the text's arithmetic needs. -/
def EnvRoomOK (e : EnvImg) : Prop :=
  e.et ≤ e.ews.length ∧ e.ews.length < 2 ^ 32 ∧ 0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64

def CrecLaidW (ws' : List (BitVec 64)) (o sz : Nat) (c : CInfoH) (fv : RecRuleFireH) : Prop :=
  ConLecheX86.Prove.Env.Laid.LaidOut ws' o c ∧ kindOf ws' o ≠ 3 ∧
    (kindOf ws' o = 6 → ConLecheX86.Prove.Env.Laid.FireWalked ws' o →
      ConLecheX86.Prove.Env.FireAt ws' (o + sz) (ConLecheX86.Prove.Env.Laid.fireBase ws' o) fv)

/-- **What the area-1 make leaves in ENV**: the new words `ews'` (same length; below `e.et` and from `e.et + sz`
unchanged), the CREC of `c` at word `e.et` with every word it reads below `e.et + sz`, its size word `sz`, and its
c5: 0 (`tb = none`), or (`tb = some t`) the offset of the table `t` inside the CREC's words; and `CrecLaidW` of the made record. -/
def CrecMadeE (e : EnvImg) (ews' : List (BitVec 64)) (sz : Nat) (c : CInfoH) (tb : Option ProjTableH)
    (fv : RecRuleFireH) : Prop :=
  ews'.length = e.ews.length ∧ e.et + sz ≤ e.ews.length ∧ AgreeBelow e.ews ews' e.et ∧
    (∀ j, e.et + sz ≤ j → ews'.getD j 0#64 = e.ews.getD j 0#64) ∧ crecSize ews' e.et = sz ∧
    CRecOK ews' (e.et + sz) e.et c ∧
    (match tb with
     | none => c5Of ews' e.et = 0
     | some t => kindOf ews' e.et = 4 ∧ e.et < c5Of ews' e.et ∧
        c5Of ews' e.et + tableWords t.numFields ≤ e.et + sz ∧
        fld (ews'.getD (c5Of ews' e.et) 0#64) 32 32 = t.numFields ∧ tableAt ews' (c5Of ews' e.et) c = t) ∧
    CrecLaidW ews' e.et sz c fv

/-- The ghost of `ib_crec_make(edi 1, rsi D)`: the state block, the ENV image, the descriptor's address and words,
the CInfoH they describe, its table (IND at area 1), BLOCK, the chunks and the word records the sources lie in. -/
structure CmE where
  S : BitVec 64
  e : EnvImg
  D : BitVec 64
  dw : List (BitVec 64)
  c : CInfoH
  tb : Option ProjTableH
  b : Blk
  R : RO
  W : WR
  fv : RecRuleFireH

/-- The sources' cells: the descriptor, BLOCK, the chunks, the word records (handed back unchanged). -/
def CmE.src (x : CmE) : SepProp := (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ ROCells x.R ∗ WRCells x.W

section Area1

variable [XHost]

/-- **`ib_crec_make(edi a ≠ 0, rsi D) → rax` at area 1**, System V leaf, stack 0 (see the module doc). -/
def crecMakeEnvC : Contract CmE where
  pre x _ := EnvCells x.S x.e ∗ x.src
  args x t := t.regs.r14.toBitVec = x.S ∧ (t.regs.rdi.toBitVec.setWidth 32).toNat ≠ 0 ∧
    t.regs.rsi.toBitVec = x.D ∧ (DescAtE x.b x.R x.W x.dw x.tb x.c ∧ FireE x.b x.R x.W x.dw x.fv x.c) ∧
    EnvRoomOK x.e ∧ x.b.top ≤ x.b.bw.length
  post x _ _ := ∃∗ ews' : List (BitVec 64), ∃∗ sz : Nat, ⌜CrecMadeE x.e ews' sz x.c x.tb x.fv⌝ ∗
    (EnvCells x.S { x.e with ews := ews', et := x.e.et + sz } ∗ x.src)
  res x t s := s.regs.rax.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * x.e.et) ∧ s.regs.rsi = t.regs.rsi
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x _ := WrOK x.S 4096 ∧ EnvAcc x.e ∧ RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W

end Area1

end ConLecheX86.Prove.F11.Blk
