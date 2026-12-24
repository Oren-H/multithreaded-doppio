import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.M4b.Ovl
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.G2

section Form

variable (T : TierI) [XHost]

/-- **The return** of an `ibXC` function (`ibC.out_ret` with the image's fact). -/
theorem ibXC.out_ret {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (hx : xpost a v st.noMem x')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v st.noMem a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ibXC T sig m xpost).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (SepProp.pure_intro ⟨hres, hx⟩)))))

/-- The give-ups of `ibXC` are `ibC`'s (the same `ends`). -/
theorem ibXC.out_end_of {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibXC T sig m xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

theorem ibXC.out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibXC T sig m xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end Form

/-! ## The descriptor of `ib_crec_make` -/

/-- The word records the maker reads besides the chunks (the caller's, written before: the lists `ib_caps_at`
made in the room), handed back unchanged. -/
abbrev WR := List (BitVec 64 × List (BitVec 64))

/-- Their cells. -/
def WRCells : WR → SepProp
  | [] => emp
  | c :: W => (c.1 ↦₆₄* c.2) ∗ WRCells W

/-- They are readable. -/
def WRAcc [XHost] : WR → Prop
  | [] => True
  | c :: W => RdOK c.1 (8 * c.2.length) ∧ WRAcc W

/-- **A counted u32 list of handles at `L`**: in BLOCK, in the read-only chunks (`LpsIn`), or one of
the word records (KCallees' `LpsAt` of its words). -/
def ListIn (b : Blk) (R : RO) (W : WR) (L : BitVec 64) (hs : List Handle) : Prop :=
  b.LpsL L hs ∨ LpsIn R L hs ∨ ∃ c ∈ W, c.1 = L ∧ LpsAt hs c.2

/-- The IND word 0's flag bits (bit 18 present, 19..23 the five flags). -/
def indFlagBits : Option ConLeche.IndFlags → Nat
  | none => 0
  | some f => 2 ^ 18 + 2 ^ 19 * f.isImpredicative.toNat + 2 ^ 20 * f.isK.toNat + 2 ^ 21 * f.hasProjections.toNat +
      2 ^ 22 * f.hasEta.toNat + 2 ^ 23 * f.hasLargeElim.toNat

/-- **The descriptor words `dw` of the CInfoH `c`** (8 words; the kinds the F11 functions make on the overlay):
word 0 the CREC's c0 low half (kind and flag bits), word 1 name | type << 32, word 2 the address of the
level-parameter list, word 3 the CREC's c3; IND: word 4 the `all` list's address, word 5 the `ctors` list's, words 6
and 7 zero (no table at area 0); CTOR: word 4 the `induct` name, words 5..7 zero; REC (no rules): words 4..7 zero. -/
def DescAt (b : Blk) (R : RO) (W : WR) (dw : List (BitVec 64)) : CInfoH → Prop
  | .indInfo cv caps => dw.length = 8 ∧
      (dw.getD 0 0#64).toNat = 4 + 2 ^ 16 * caps.eta.toNat + 2 ^ 17 * caps.neverZero.toNat + indFlagBits caps.flags ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = caps.nparams + 2 ^ 32 * caps.nIdx ∧ caps.nparams < 2 ^ 32 ∧ caps.nIdx < 2 ^ 32 ∧
      ListIn b R W (dw.getD 4 0#64) caps.all ∧ ListIn b R W (dw.getD 5 0#64) caps.ctors ∧
      dw.getD 6 0#64 = 0#64 ∧ dw.getD 7 0#64 = 0#64
  | .ctorInfo cv nP nF T => dw.length = 8 ∧ dw.getD 0 0#64 = 5#64 ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = nP + 2 ^ 32 * nF ∧ nP < 2 ^ 32 ∧ nF < 2 ^ 32 ∧ (dw.getD 4 0#64).toNat = T ∧
      dw.getD 5 0#64 = 0#64 ∧ dw.getD 6 0#64 = 0#64 ∧ dw.getD 7 0#64 = 0#64
  | .recInfo cv mI rP isK rules => rules = [] ∧ dw.length = 8 ∧ (dw.getD 0 0#64).toNat = 6 + 2 ^ 8 * isK.toNat ∧
      (lo32 dw 1).toNat = cv.name ∧ (hi32 dw 1).toNat = cv.type ∧ ListIn b R W (dw.getD 2 0#64) cv.lps ∧
      (dw.getD 3 0#64).toNat = mI + 2 ^ 32 * rP ∧ mI < 2 ^ 32 ∧ rP < 2 ^ 32 ∧
      dw.getD 4 0#64 = 0#64 ∧ dw.getD 5 0#64 = 0#64 ∧ dw.getD 6 0#64 = 0#64 ∧ dw.getD 7 0#64 = 0#64
  | _ => False

/-- The handles a CInfoH's CREC names, live in the store: the name a NAME node, the type an expression node, the
level parameters and the lists' names NAME nodes (`ovl_push` reads the name; the CREC's readers the rest). -/
def CInfoLive (st : Store) : CInfoH → Prop
  | .indInfo cv caps => CVLiveN st cv ∧ (∀ n ∈ caps.all, LiveNm st n) ∧ ∀ n ∈ caps.ctors, LiveNm st n
  | .ctorInfo cv _ _ T => CVLiveN st cv ∧ LiveNm st T
  | .recInfo cv _ _ _ _ => CVLiveN st cv
  | _ => False

/-! ## The three contracts -/

section Makers

variable (T : TierI) [XHost]

/-- The ghost of `ib_crec_make(edi 0, rsi D)`: the descriptor's address and words, the CInfoH they describe, BLOCK,
the chunks and the word records its lists lie in. -/
structure CmA where
  D : BitVec 64
  dw : List (BitVec 64)
  c : CInfoH
  b : Blk
  R : RO
  W : WR

structure OvA where
  r : BitVec 64
  c : CInfoH

def PushOK (st : Store) (c : CInfoH) : Prop :=
  CNames st c ∧ (st.decodeE c.cv.type).isSome = true ∧ ConstLive st c ∧ ConstDecs st c

structure LookupOK (st : Store) (fe : EnvV) : Prop where
  names : NamesOK st fe
  types : FoundTypes st fe
  tctors : TableCtors st fe
  lives : FoundLives st fe
  tbodies : TableBodies st fe
  decs : FoundDecs st fe

end Makers

/-- **The pop's conditional step in the count form**: the bump when `c`, nothing otherwise, is
`bumpLGenN` at the count `if c then 1 else 0`. -/
theorem ite_bumpLGen_eq_bumpLGenN {σ : Type} [IndCtx σ] (c : Prop) [Decidable c] :
    (if c then @bumpLGen σ _ else pure ()) = @bumpLGenN σ _ (if c then 1 else 0) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

end ConLecheX86.Prove.F11.G2
