import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.ArmsBase
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Walk (MemoOK StampsLe clearStamps aWords)

namespace ConLecheX86.Prove.F9.PinsC.DivModPinVar

open ConLecheX86.Prove.F9.PinsC

/-! ## `pn_variant`'s answer is the parsed record -/

/-- A variant `pnVariant` returns at `k` is the parsed record `k` of the new pin state. -/
theorem pnVariant_parsed {anonH lzH k : Nat} {st st' : Store} {ps ps' : Pins.PinSt} {p : Pins.PinSetH}
    (h : Pins.pnVariant anonH lzH k st ps = .ok (some p, st', ps')) : ps'.parsed[k]? = some p := by
  unfold Pins.pnVariant at h
  split at h
  · next hk =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Array.getElem?_eq_getElem hk
  · split at h
    · next hk =>
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · next p' st'' _ =>
              simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [hk]
              simp
    · simp at h

theorem pnVariant_lt {anonH lzH k : Nat} {st st' : Store} {ps ps' : Pins.PinSt} {p : Pins.PinSetH}
    (h : Pins.pnVariant anonH lzH k st ps = .ok (some p, st', ps')) : k < ps'.parsed.size := by
  have := pnVariant_parsed h
  rcases Nat.lt_or_ge k ps'.parsed.size with hk | hk
  · exact hk
  · rw [Array.getElem?_eq_none hk] at this; simp at this

/-! ## The op block of a parsed record -/

abbrev blkW (k f : Nat) : Nat := 256 * k + 16 + 16 * f

theorem blkAddr_eq (W : BitVec 64) (k f : Nat) : blkAddr W k f = W + BitVec.ofNat 64 (8 * blkW k f) := by
  unfold blkAddr blkW; congr 2; omega

/-- The op block `f` of the parsed record `k`. -/
theorem opblk_ok {ps : Pins.PinSt} {recs : List (BitVec 64)} {k f : Nat} {q : Pins.PinSetH}
    (hR : PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) (hf : f < 11) :
    ConLecheX86.Prove.Pins.OpBlockOK recs (blkW k f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f []) := by
  obtain ⟨_, _, hrec⟩ := hR
  have hk : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : ps.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have := (hrec k hk).2.2.2.2 f hf
  rw [he] at this
  exact this

/-- The record index of a parsed variant is below 8. -/
theorem parsed_lt8 {ps : Pins.PinSt} {recs : List (BitVec 64)} {k : Nat} {q : Pins.PinSetH}
    (hR : PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) : k < 8 := by
  have hk : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have := hR.2.1; omega

/-- The words the text reads lie inside PNSET's 2048 words. -/
theorem blkW_lt {k f j : Nat} (hk : k < 8) (hf : f < 11) (hj : j < 16) : blkW k f + j < 2048 := by
  unfold blkW; omega

/-! ## Store steps in a row -/

theorem cacheWordsQ_lt {v : Node} {w : Nat} (hw : w ∈ cacheWordsQ v) : w < v.words := by
  have h3 : ∀ x : NodeE, 3 ≤ (Node.e x).words := by
    intro x; cases x <;> simp only [Node.words] <;> (try split) <;> omega
  rcases v with x | l | us | nn | str | b
  · cases x with
    | const c us =>
      simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [Node.words]
    | _ =>
      simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact Nat.lt_of_lt_of_le (by decide) (h3 _)
  · simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; simp [Node.words]
  · simp [cacheWordsQ] at hw
  · simp only [cacheWordsQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; cases nn <;> simp [Node.words]
  · simp [cacheWordsQ] at hw
  · simp [cacheWordsQ] at hw

/-- **Two store steps are one** (the middle image stands for its store). -/
theorem storeStepQ_trans {st₀ st₁ st₂ : Store} {i₀ i₁ i₂ : StoreImg} (h1 : StoreStepQ st₀ st₁ i₀ i₁)
    (hr1 : StoreImgOK st₁ i₁) (h2 : StoreStepQ st₁ st₂ i₁ i₂) : StoreStepQ st₀ st₂ i₀ i₂ := by
  obtain ⟨x1, g1, c1, d1, n1, s1, r1⟩ := h1
  obtain ⟨x2, g2, c2, d2, n2, s2, r2⟩ := h2
  refine ⟨Store.Ext.trans x1 x2, Grow.trans g1 g2, ?_, d2.trans d1, n2.trans n1, s2.trans s1,
    ConLecheX86.Prove.View.StoreStepR.trans x1 d1 n1 s1 r1 r2⟩
  intro h ent h2s h0n w hw
  cases h1s : st₁.nodes[h]? with
  | none => exact c2 h ent h2s h1s w hw
  | some ent' =>
    have he : ent' = ent := by
      have := x2.nodes h ent' h1s
      rw [h2s] at this; exact (Option.some.inj this).symm
    subst he
    have hsp : h + ent'.node.words ≤ st₁.top := (hr1.wf.span h ent' h1s).2
    have hlt : w < ent'.node.words := cacheWordsQ_lt hw
    have hin : h + w < i₁.top := by rw [hr1.top]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt h) hsp
    exact (g2.old (h + w) hin).trans (c1 h ent' h1s h0n w hw)

/-- **Two store functions' steps are one** (the middle ghost's image stands for its store: `QRep`). -/
theorem makeStep_trans {T : Tables} {x₀ x₁ x₂ : QX T} (h1 : MakeStep x₀ x₁) (hr1 : StoreImgOK x₁.st x₁.img)
    (h2 : MakeStep x₁ x₂) : MakeStep x₀ x₂ := by
  obtain ⟨a1, b1, s1, v1, e1, i1, h1', f1, l1, w1, o1, t1⟩ := h1
  obtain ⟨a2, b2, s2, v2, e2, i2, h2', f2, l2, w2, o2, t2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, storeStepQ_trans s1 hr1 s2, v2.trans v1, e2.trans e1, i2.trans i1,
    h2'.trans h1', Nat.le_trans f2 f1, l2.trans l1, w2.trans w1, o2.trans o1, fun h => t2 (t1 h)⟩

/-- A store step that makes nothing. -/
theorem storeStepQ_refl (st : Store) (img : StoreImg) : StoreStepQ st st img img :=
  ⟨Store.Ext.refl st, Grow.refl img, (fun _ _ h h' => by rw [h] at h'; cases h'), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl st⟩

/-- **A change of the walk memo alone is a store function's step** (the walk begin, `walk_wrap`). -/
theorem makeStep_walk {T : Tables} (x : QX T) (gen : BitVec 32) (ws : List (BitVec 64)) :
    MakeStep x { x with gen := gen, ws := ws } :=
  ⟨rfl, rfl, storeStepQ_refl _ _, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id⟩

/-- `MakeStep` is reflexive. -/
theorem makeStep_refl {T : Tables} (x : QX T) : MakeStep x x :=
  ⟨rfl, rfl, storeStepQ_refl _ _, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id⟩

/-! ## The walk begin (`addl $1, 532(%r14)`; `walk_wrap` on the carry) -/

/-- No carry: the cells stand for the same state with the generation up. -/
theorem QRep.bump {T : Tables} {x : QX T} (h : QRep x) (hnc : x.gen.toNat + 1 < 2 ^ 32) :
    QRep { x with gen := x.gen + 1#32 } :=
  { h with stamps := (ConLecheX86.Prove.Walk.memo_bump h.stamps hnc).2.1 }

/-- After `walk_wrap`: the cells stand for the same state with the generation 1 and every stamp cleared. -/
theorem QRep.wrap {T : Tables} {x : QX T} (h : QRep x) :
    QRep { x with gen := 1#32, ws := clearStamps x.ws } :=
  { h with
    wlen := by rw [ConLecheX86.Prove.Walk.length_clearStamps]; exact h.wlen
    stamps := (ConLecheX86.Prove.Walk.memo_wrap h.wlen).2.1 }

/-- No carry: the memo of kind 15 holds any predicate at the new generation. -/
theorem memo15_bump {T : Tables} {x : QX T} (h : QRep x) (hnc : x.gen.toNat + 1 < 2 ^ 32)
    (P : BitVec 64 → BitVec 32 → Prop) : MemoOK P kSall (x.gen + 1#32) x.ws :=
  (ConLecheX86.Prove.Walk.memo_bump h.stamps hnc).1 P kSall (by decide)

/-- After `walk_wrap`: the memo of kind 15 holds any predicate. -/
theorem memo15_wrap {T : Tables} {x : QX T} (h : QRep x) (P : BitVec 64 → BitVec 32 → Prop) :
    MemoOK P kSall 1#32 (clearStamps x.ws) :=
  (ConLecheX86.Prove.Walk.memo_wrap h.wlen).1 P kSall (by decide)

/-- The carry of `addl $1` on the generation: exactly at `2^32 - 1`. -/
theorem gen_carry_iff (g : BitVec 32) : g.toNat + 1 < 2 ^ 32 ↔ g ≠ 4294967295#32 := by
  constructor
  · intro h he; subst he; simp at h
  · intro h
    have := g.isLt
    have : g.toNat ≠ 4294967295 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    omega

/-! ## The machine's subst loop: a chain of `scaM` calls -/

/-- **The machine's walks of a list** (`subst_const_all` on each element, the store threaded; each call's memo
invariant is the machine's, its result the empty-memo walk's: `substConstAllC`). -/
def scaList (n r : Nat) : List Nat → Store → Option (List Nat × Store)
  | [], st => some ([], st)
  | e :: es, st =>
    match scaM n r st e with
    | some (e', st₁) =>
      match scaList n r es st₁ with
      | some (es', st₂) => some (e' :: es', st₂)
      | none => none
    | none => none

/-- One more walk at the end of the chain. -/
theorem scaList_snoc {n r : Nat} : ∀ (es : List Nat) {st st₁ st₂ : Store} {hs : List Nat} {e e' : Nat},
    scaList n r es st = some (hs, st₁) → scaM n r st₁ e = some (e', st₂) →
    scaList n r (es ++ [e]) st = some (hs ++ [e'], st₂)
  | [], st, st₁, st₂, hs, e, e', h1, h2 => by
    simp only [scaList, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [List.nil_append, scaList, h2, List.nil_append]
  | a :: es, st, st₁, st₂, hs, e, e', h1, h2 => by
    simp only [scaList] at h1
    split at h1
    · next a' sa ha =>
      split at h1
      · next hs' sb hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have ih := scaList_snoc es hb h2
        simp only [List.cons_append, scaList, ha, ih]
      · simp at h1
    · simp at h1

/-- The chain on a prefix one longer. -/
theorem scaList_take_succ {n r : Nat} {es : List Nat} {i : Nat} (hi : i < es.length) {st st₁ st₂ : Store}
    {hs : List Nat} {e' : Nat} (h1 : scaList n r (es.take i) st = some (hs, st₁))
    (h2 : scaM n r st₁ es[i] = some (e', st₂)) : scaList n r (es.take (i + 1)) st = some (hs ++ [e'], st₂) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  exact scaList_snoc _ h1 h2

/-- The result list of a chain has the input's length. -/
theorem scaList_length {n r : Nat} : ∀ (es : List Nat) {st st' : Store} {hs : List Nat},
    scaList n r es st = some (hs, st') → hs.length = es.length
  | [], st, st', hs, h => by
    simp only [scaList, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | a :: es, st, st', hs, h => by
    simp only [scaList] at h
    split at h
    · split at h
      · next hs' sb hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons, scaList_length es hb]
      · simp at h
    · simp at h

/-- **The machine's chain is the memo-free list walk** (SubstMemo's `substAllFList`; with
`substConstAllListH_eq_F` it is the model's `substConstAllListH`). -/
theorem scaList_eq_F {n r : Nat} {N : Name} {R : Expr} : ∀ (es : List Nat) {st : Store}, st.WF →
    st.decodeN n = some N → st.decodeE r = some R → scaList n r es st = substAllFList n r es st
  | [], st, _, _, _ => rfl
  | e :: es, st, hwf, hn, hr => by
    have h1 : scaM n r st e = substAllF n r st e := scaM'_eq_F hwf hn hr e
    simp only [scaList, substAllFList, h1]
    cases hF : substAllF n r st e with
    | none => rfl
    | some p =>
      obtain ⟨e', st₁⟩ := p
      obtain ⟨hwf₁, hx⟩ := (substAllF_grows hwf hn hr hF).wf_ext hwf
      dsimp only
      rw [scaList_eq_F es hwf₁ (decodeN_ext hx hn) (decodeE_ext hx hr)]
      cases substAllFList n r es st₁ with
      | none => rfl
      | some p => rfl

/-! ## The call of `pn_variant` through `PinsVI.pv` -/

section Call

variable [XHost] (A : ArmsI)

/-- **`callq pn_variant` at the arms' view** (`wpS_callR'`, the caller's stack room `D` in one piece): the view
`A.V S B σ g` is split by `PinsVI.pv` into `pn_variant`'s cells and a frame, the call runs over `pnVariantEC`, and
after the return the cells are the view of `withPin A σ st' ps'` in a grown layout: the continuation gets M6's
answer `pnVariant σ.inl.1 σ.inl.2 v (stO A σ) σ.pst = .ok (r, st', ps')`, `rax` as `VarRes`, the growth, the view
and the stack bottom kept, and the pin invariants of `σ`. A give-up of `pn_variant` is an end with the frame `Fr`. -/
theorem wpS_call_pv {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {T : Tables} {W : BitVec 64} (hV : PinsVI A T W) {dPV : Nat}
    (hPV : ConLecheX86.Prove.Pins.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_variant").toBitVec)
    {S B lo : BitVec 64} {σ : DS A.C} {g : A.G} {v D : Nat} {Fr : SepProp}
    (hlo : A.LoOK g lo) (hroom : 8 + dPV ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (A.V S B σ g ∗ Fr))
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B) (hdi : s.regs.rdi.toBitVec.toNat = v)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hacc : A.Acc S B)
    (hstk : StackAt dPV (s.regs.get64 .rsp - 8))
    (hret : ∀ (s' : MachineData) (r : Option Pins.PinSetH) (st' : Store) (ps' : Pins.PinSt) (gA : A.G),
      Pins.pnVariant σ.inl.1 σ.inl.2 v (stO A σ) σ.pst = .ok (r, st', ps') →
      ConLecheX86.Prove.Pins.VarRes W v r (afterCall s s').regs.rax.toBitVec →
      A.Grows σ g (withPin A σ st' ps') gA → A.fv (withPin A σ st' ps') gA = A.fv σ g → A.LoOK gA lo →
      PinsDSOK A σ →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
        (A.V S B (withPin A σ st' ps') gA ∗ Fr))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ Fr) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_held (V := A.V S B σ g) (Rest := memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ Fr)
    (entails_trans hmem (Entails.of_eq (by ac_rfl))) (fun hH => ?_)
  obtain ⟨x, F, hent, hst, hps, han, hlz, hk, hW, hok, hpins, hacc', hclose⟩ := hV.pv S B σ g lo v hlo hH
  have e14 : ∀ ra : Int64, (callEntry s ra).noMem.regs.r14.toBitVec = S := fun _ => h14
  have e15 : ∀ ra : Int64, (callEntry s ra).noMem.regs.r15.toBitVec = B := fun _ => h15
  refine wpS_callR' htgt hPV (x := x) (F := F ∗ Fr) hroom hD ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · refine SepProp.entails_trans hmem (sepConj_mono_right ?_)
    rw [pvCells_preE, e14, e15, ← sepConj_assoc]
    exact sepConj_mono_left hent
  · exact ⟨by rw [hk]; exact hdi, hok⟩
  · intro s' _ m hm
    obtain ⟨hh, ⟨h1, h23, hd, rfl, hr1, ⟨h21, h22, hd2, rfl, hpost, hFF⟩⟩, hmatch⟩ := hm
    obtain ⟨st', w', ps', recs', pb', g', hpc⟩ := hpost
    dsimp only at hpc
    rw [pure_sepConj] at hpc
    obtain ⟨⟨⟨r, hpn, hvr⟩, hso, hse, hwg, _, hpo, hpb, hdo, hdk, hfr, hgeo⟩, hC⟩ := hpc
    have hpn' : Pins.pnVariant x.anonH x.lzH v x.st x.ps = .ok (r, st', ps') := by rw [← hk]; exact hpn
    obtain ⟨gA, hcl, hgr, hfv, hloA⟩ := hclose st' w' ps' recs' pb' g' r hpn'
      ⟨hso, hpo, hpb, hok.2.2.2.1, hdo, hse⟩ hwg hdk hfr hgeo
    have hpnσ : Pins.pnVariant σ.inl.1 σ.inl.2 v (stO A σ) σ.pst = .ok (r, st', ps') := by
      rw [← han, ← hlz, ← hst, ← hps]; exact hpn'
    have hvr' : ConLecheX86.Prove.Pins.VarRes W v r (afterCall s s').regs.rax.toBitVec := by
      rw [← hW, ← hk]; exact hvr
    refine hret s' r st' ps' gA hpnσ hvr' hgr hfv hloA hpins m ?_
    have hC' : (PVCells S B (pvAfter x st' w' ps' recs' pb' g')).holds h21 := by
      rw [← e14 0, ← e15 0]; exact hC
    have hAV : (A.V S B (withPin A σ st' ps') gA ∗ Fr).holds (h21.union h22) := by
      obtain ⟨hF1, hF2, hdF, hu, hFh, hFrh⟩ := hFF
      subst hu
      have hd' := (X86WP.Heap.Heap.disjoint_union_right hdF).mp hd2
      refine ⟨h21.union hF1, hF2, ?_, ?_, hcl _ ⟨h21, hF1, hd'.1, rfl, hC', hFh⟩, hFrh⟩
      · exact (X86WP.Heap.Heap.disjoint_union_left hd'.1).mpr ⟨hd'.2, hdF⟩
      · exact (X86WP.Heap.Heap.union_assoc _ _ _).symm
    exact ⟨_, ⟨h1, h21.union h22, hd, rfl, hr1, hAV⟩, hmatch⟩
  · intro ra a' s' hends hsat
    refine hend ra a' s' hends (SepProp.Satisfies.mono ?_ hsat)
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  · have := hacc' hacc
    have f14 : (callEntry s 0).regs.r14.toBitVec = S := h14
    have f15 : (callEntry s 0).regs.r15.toBitVec = B := h15
    show ConLecheX86.Prove.Pins.pnVariantC.acc x (callEntry s 0).noMem
    simp only [ConLecheX86.Prove.Pins.pnVariantC, MachineData.noMem, f14, f15]
    exact this

end Call

end ConLecheX86.Prove.F9.PinsC.DivModPinVar
