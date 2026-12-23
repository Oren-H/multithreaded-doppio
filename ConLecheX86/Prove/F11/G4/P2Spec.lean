-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P2

open ConLecheX86.Prove.F11

/-! ## The room's records -/

/-- **The room bytes `[rt, rt')` hold the records `R`**, the rest any: `R` and a remainder `J` that, together,
are the bytes. -/
def RoomHas (rt rt' : BitVec 64) (R : SepProp) : SepProp :=
  ∃∗ J : SepProp, ⌜(R ∗ J) ⊢ memRegion rt (rt'.toNat - rt.toNat)⌝ ∗ (R ∗ J)

/-- The records forgotten: the bytes. -/
theorem RoomHas.forget {rt rt' : BitVec 64} {R : SepProp} :
    RoomHas rt rt' R ⊢ memRegion rt (rt'.toNat - rt.toNat) := by
  exact Entails.sepExists_elim fun J => Entails.pure_left fun h => h

/-- `n` bytes at `a` lie in `[rt, rt')`. -/
def InRoom (rt rt' a : BitVec 64) (n : Nat) : Prop := rt.toNat ≤ a.toNat ∧ a.toNat + n ≤ rt'.toNat

/-! ## What the store must hold for a G and a TMAJ -/

/-- A TMAJ's handles are of the store: P1's `TmLive` (`ind` a name, `lvls` a level list: what `st_mk_const` asks)
and the ds live expressions. -/
def TmLiveD (st : Store) (M : TargetMajor) : Prop := P1.TmLive st M ∧ ∀ h ∈ M.ds, LiveE st h

/-- The handles of a generated constructor are of the store: its name, its declared and walked types (P6's
fields). -/
structure CctLive (st : Store) (x : ClassCtor) : Prop where
  name : (st.decodeN x.cv.name).isSome
  tyD : LiveE st x.tyD
  tyN : LiveE st x.tyN

/-- **The handles of a G are of the store**: params, formerTys, pre live expressions, every class `TmLiveD`, `elim`
a level, every generated constructor `CctLive` (the union of P5's and P6's fields). -/
structure GLive (st : Store) (g : ClassGen) : Prop where
  params : ∀ h ∈ g.params, LiveE st h
  formers : ∀ h ∈ g.formerTys, LiveE st h
  pre : ∀ h ∈ g.pre, LiveE st h
  cls : ∀ M ∈ g.cls, TmLiveD st M
  elim : (st.decodeL g.elim).isSome
  ctors : ∀ xs ∈ g.ctors, ∀ x ∈ xs, CctLive st x

theorem isSome_decodeN_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeN h).isSome) :
    (st'.decodeN h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeN_ext hx hn]; rfl

theorem isSome_decodeLs_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeLs_ext hx hn]; rfl

theorem isSome_decodeL_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeL_ext hx hn]; rfl

theorem TmLiveD.ext {st st' : Store} {M : TargetMajor} (hx : st.Ext st') (h : TmLiveD st M) : TmLiveD st' M :=
  ⟨⟨isSome_decodeN_ext hx h.1.1, isSome_decodeLs_ext hx h.1.2⟩, fun e he => (h.2 e he).ext hx⟩

theorem CctLive.ext {st st' : Store} {x : ClassCtor} (hx : st.Ext st') (h : CctLive st x) : CctLive st' x :=
  ⟨isSome_decodeN_ext hx h.name, h.tyD.ext hx, h.tyN.ext hx⟩

theorem GLive.ext {st st' : Store} {g : ClassGen} (hx : st.Ext st') (h : GLive st g) : GLive st' g :=
  ⟨fun e he => (h.params e he).ext hx, fun e he => (h.formers e he).ext hx, fun e he => (h.pre e he).ext hx,
    fun M hM => (h.cls M hM).ext hx, isSome_decodeL_ext hx h.elim,
    fun xs hxs x hx' => (h.ctors xs hxs x hx').ext hx⟩

/-! ## The models -/

section Models

variable {σ : Type} [IndCtx σ]

/-- **`ClassGen.major` after its first step** (`targetMajorAt g.cls c`): `ib_gen_major`'s model, `ci` the class. -/
def majorAfter (g : ClassGen) (ci : TargetMajor) (c d : Nat) : AM σ (Option (List Handle × Handle)) := do
  let fty ← exprGetD g.formerTys c
  match ← instPisWith ci.ds fty with
  | none => pure none
  | some ty =>
    match ← openPisAtFvarsF ci.nIdx ty d with
    | none => pure none
    | some (ifs, _) => do
      let hd ← internE (.const ci.ind ci.lvls)
      let maj ← mkAppN hd (ci.ds ++ ifs)
      pure (some (ifs, maj))

/-- `ClassGen.major` is `targetMajorAt` (the caller's `ib_tmaj_at`), then `majorAfter`. -/
theorem major_eq (g : ClassGen) (c d : Nat) :
    (g.major c d : AM σ _) = (do let ci ← targetMajorAt g.cls c; majorAfter g ci c d) := rfl

end Models

variable (T : TierI) [XHost]

/-! ## `ib_gen_ih_parts(rdi = G, rsi = t, rdx = tele, rcx = w, r8 = d) -> rax = IHP | 0` -/

/-- The ghost of `ib_gen_ih_parts`: the G (address, model, its words) and the four numbers. -/
structure IhA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  t : Nat
  tele : Nat
  w : Handle
  d : Nat

/-- An IHP's cells at `a` with the words `iw`: the three words, owned, and its two lists (owned, readable). -/
def IhpAt (a : BitVec 64) (iw : List (BitVec 64)) (xs idx : List Handle) : SepProp :=
  (a ↦₆₄* iw) ∗ P1.HsOut (ihpXs iw) xs ∗ P1.HsOut (ihpIdx iw) idx

/-- An IHP made in the room `[rt, rt')` at `a`, owned: its words `iw` (chosen outside the room's remainder, so
that the remainder tiles the room with them), its two lists (`IHP_XS` the `tele` fvars, `IHP_IDX` the leaf's
arguments after `nPc`), each inside `[rt, rt')`, the rest of the room any. -/
def IhpOwn (rt rt' a : BitVec 64) (xs idx : List Handle) : SepProp :=
  ∃∗ iw : List (BitVec 64), ⌜IhpOK xs idx iw ∧ RdOK a 24 ∧ InRoom rt rt' a 24 ∧
      InRoom rt rt' (ihpXs iw) (4 * xs.length) ∧ InRoom rt rt' (ihpIdx iw) (4 * idx.length)⌝ ∗
    RoomHas rt rt' (IhpAt a iw xs idx)

/-- The answer: `0` for none, else the IHP's address. -/
def ihRes (v : Option (List Handle × List Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0
  | some (xs, idx) => (∀ h ∈ xs, LiveE σ'.store h) ∧ ∀ h ∈ idx, LiveE σ'.store h

/-- The signature of `ib_gen_ih_parts` (stack: 56 bytes of frame, the return address, the callees' `nd`). -/
def ihSig (nd : Nat) : ISig IhA (Option (List Handle × List Handle)) where
  regs σ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec.toNat = x.t ∧ t.regs.rdx.toBitVec.toNat = x.tele ∧
    t.regs.rcx.toBitVec.toNat = x.w ∧ t.regs.r8.toBitVec.toNat = x.d ∧ LiveE σ.store x.w
  res := ihRes
  xcells x := GRO x.G x.g x.q
  out x v s rt rt' := match v with
    | none => memRegion rt (rt'.toNat - rt.toNat)
    | some (xs, idx) => ⌜xs.length = x.tele⌝ ∗ IhpOwn rt rt' s.regs.rax.toBitVec xs idx
  need := nd + 64

/-- **`ib_gen_ih_parts`**: M4b's `g.ihParts t tele w d` at `T.I`. -/
def ihPartsIC (nd : Nat) : Contract (IArgs T IhA) :=
  ibC T (ihSig nd) (fun x _ => @ClassGen.ihParts RState T.I x.g x.t x.tele x.w x.d)

/-! ## `ib_gen_major(rdi = G, rsi = ci, rdx = c, rcx = d) -> rax = maj | 0, rdx = ifs L | 0` -/

/-- The ghost of `ib_gen_major`: the G, the class's TMAJ (address `ci`, model `M`: what `ib_tmaj_at` gave the
caller), `c` and `d`. -/
structure MajA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  ci : BitVec 64
  M : TargetMajor
  c : Nat
  d : Nat

/-- The answer: `rax = rdx = 0` for none, else `rax` the major (a live node), the index fvars live. -/
def majRes (v : Option (List Handle × Handle)) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | none => s.regs.rax.toBitVec.toNat = 0 ∧ s.regs.rdx.toBitVec.toNat = 0
  | some (ifs, maj) => s.regs.rax.toBitVec.toNat = maj ∧ LiveE σ'.store maj ∧ ∀ h ∈ ifs, LiveE σ'.store h

/-- The signature of `ib_gen_major` (stack: 40 bytes of frame, the return address, the callees' `nd`). -/
def majSig (nd : Nat) : ISig MajA (Option (List Handle × Handle)) where
  regs σ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec = x.ci ∧ t.regs.rdx.toBitVec.toNat = x.c ∧
    t.regs.rcx.toBitVec.toNat = x.d ∧ GLive σ.store x.g ∧ TmLiveD σ.store x.M
  res := majRes
  xcells x := GRO x.G x.g x.q ∗ TmajRO x.ci x.M
  out x v s rt rt' := match v with
    | none => memRegion rt (rt'.toNat - rt.toNat)
    | some (ifs, _) => ⌜ifs.length = x.M.nIdx ∧ InRoom rt rt' s.regs.rdx.toBitVec (4 * ifs.length)⌝ ∗
        RoomHas rt rt' (P1.HsOut s.regs.rdx.toBitVec ifs)
  need := nd + 48

/-- **`ib_gen_major`**: M4b's `majorAfter g M c d` at `T.I` (`ClassGen.major` after `targetMajorAt`, `major_eq`). -/
def majorIC (nd : Nat) : Contract (IArgs T MajA) :=
  ibC T (majSig nd) (fun x _ => @majorAfter RState T.I x.g x.M x.c x.d)

/-! ## `ib_gen_motive_ty(rdi = G, rsi = c, rdx = d) -> rax = ty | 0` -/

/-- The ghost of `ib_gen_motive_ty`: the G, `c` and `d`. -/
structure MotA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  c : Nat
  d : Nat

/-- The signature of `ib_gen_motive_ty` (stack: 56 bytes of frame, the return address, the callees' `nd`); the
records it makes (a default TMAJ, the index fvars, the binders) are left in the room as bytes. -/
def motSig (nd : Nat) : ISig MotA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec.toNat = x.c ∧ t.regs.rdx.toBitVec.toNat = x.d ∧
    GLive σ.store x.g
  res := resOH
  xcells x := GRO x.G x.g x.q
  need := nd + 64

/-- **`ib_gen_motive_ty`**: M4b's `g.motiveTy c d` at `T.I`. -/
def motiveTyIC (nd : Nat) : Contract (IArgs T MotA) :=
  ibC T (motSig nd) (fun x _ => @ClassGen.motiveTy RState T.I x.g x.c x.d)

end ConLecheX86.Prove.F11.G4.P2
