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

/-- **THE CALL RULE OF `ibXC`** (`wpS_callI` with the image's fact handed to the continuation). -/
theorem wpS_callIX {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ} {xpost : IArgs T β → γ → MachineData → KImg T.V → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibXC T sig m xpost).Meets 0 f) (y : IArgs T β)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → xpost y v (afterCall s s').noMem x' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' (sig.xcells y.a ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  · refine ⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta ibXC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hrt, hroom'⟩, hx⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hrt hroom' hx mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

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

def crecMakeIC (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (nd : Nat) : Contract (IArgs T CmA) :=
  ibXC T { regs := fun σ x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = 0 ∧ t.regs.rsi.toBitVec = x.D ∧
              DescAt x.b x.R x.W x.dw x.c ∧ CInfoLive σ.store x.c ∧ x.b.top ≤ x.b.bw.length,
            res := fun _ _ _ => True,
            xcells := fun x => (x.D ↦₆₄* x.dw) ∗ x.b.cells ∗ ROCells x.R ∗ WRCells x.W,
            xacc := fun x => RdOK x.D (8 * x.dw.length) ∧ x.b.acc ∧ ROAcc x.R ∧ WRAcc x.W,
            out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
            need := nd }
    (fun _ _ => pure ())
    (fun a _ s x' => CR x'.env s.regs.rax.toBitVec a.a.c)

structure OvA where
  r : BitVec 64
  c : CInfoH

def ovlPushIC (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (nd : Nat) : Contract (IArgs T OvA) :=
  ibWC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.r ∧ ∃ v, σ.store.node? x.c.cv.name = some (.n v),
            res := fun _ _ _ => True,
            out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
            view := fun x fe _ => fe.pushOvl x.c,
            need := nd }
    (fun _ => emp) (fun _ _ => @bumpLGen RState T.I) (fun a => CR a.x.env a.a.r a.a.c)

def ovlPopToIC (nd : Nat) : Contract (IArgs T N1) :=
  ibC T { regs := fun _ x t => t.regs.rdi.toBitVec.toNat = x.v,
          res := fun _ _ _ => True,
          out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
          view := fun x fe _ => fe.popOvlTo x.v,
          need := nd }
    (fun x fe => if x.v < fe.ovl.length then @bumpLGen RState T.I else pure ())

def PushOK (st : Store) (c : CInfoH) : Prop :=
  CNames st c ∧ (st.decodeE c.cv.type).isSome = true ∧ ConstLive st c ∧ ConstDecs st c

structure LookupOK (st : Store) (fe : EnvV) : Prop where
  names : NamesOK st fe
  types : FoundTypes st fe
  tctors : TableCtors st fe
  lives : FoundLives st fe
  tbodies : TableBodies st fe
  decs : FoundDecs st fe

def ovlPushICN (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (nd : Nat) : Contract (IArgs T OvA) :=
  ibWC T { regs := fun σ x t => t.regs.rdi.toBitVec = x.r ∧ (∃ v, σ.store.node? x.c.cv.name = some (.n v)) ∧
              PushOK σ.store x.c,
            res := fun _ _ _ => True,
            out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
            view := fun x fe _ => fe.pushOvl x.c,
            need := nd }
    (fun _ => emp) (fun _ _ => @bumpLGen RState T.I) (fun a => CR a.x.env a.a.r a.a.c)

def ovlPopToICN (nd : Nat) : Contract (IArgs T N1) :=
  ibWC T { regs := fun _ x t => t.regs.rdi.toBitVec.toNat = x.v,
           res := fun _ _ _ => True,
           out := fun _ _ _ rt rt' => ⌜rt' = rt⌝,
           view := fun x fe _ => fe.popOvlTo x.v,
           need := nd }
    (fun _ => emp) (fun x fe => if x.v < fe.ovl.length then @bumpLGen RState T.I else pure ())
    (fun a => LookupOK a.σ.store (a.fe.popOvlTo a.a.v))

end Makers

/-- **The push's step in the count form**: one bump is `bumpLGenN 1`; both sides are `modify`. -/
theorem bumpLGen_eq_bumpLGenN {σ : Type} [IndCtx σ] : @bumpLGen σ _ = @bumpLGenN σ _ 1 := rfl

/-- **The pop's conditional step in the count form**: the bump when `c`, nothing otherwise, is
`bumpLGenN` at the count `if c then 1 else 0`. -/
theorem ite_bumpLGen_eq_bumpLGenN {σ : Type} [IndCtx σ] (c : Prop) [Decidable c] :
    (if c then @bumpLGen σ _ else pure ()) = @bumpLGenN σ _ (if c then 1 else 0) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

end ConLecheX86.Prove.F11.G2
