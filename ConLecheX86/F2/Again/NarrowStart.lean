import ConLecheX86.F2.Again.GoTail
import ConLecheX86.F2.Compose.HostFirst
import ConLecheX86.F2.Compose.SupplyF2MI
import ConLecheX86.F2.Prove.F9.ArenaUnitsC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (Store)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.Store (Retie)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is stack_facts)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.F2.Model.Layout (EL_UNIT_SHIFT W_SMALL_MIN W_STACK_LO)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.Prove.F9.Top (FrontGhost)

namespace ConLecheX86.F2.Again.Narrow

/-! ## The blocks of the part -/

/-- The bytes of a block of the work region. -/
theorem block_byte (a : CallArgs) (o j : Nat) : BitVec.ofNat 64 (((Wof a).toNat + (o + j)) % 2 ^ 64) = Wof a + BitVec.ofNat 64 (o + j) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

/-- A block of the work region that touches none of the five. -/
structure Beside (a : CallArgs) (o n : Nat) : Prop where
  inside : o + n ≤ Lof a
  decl : Two (o, n) ((mapOf a).decl, 32 * (mapOf a).cDecl)
  block : Two (o, n) ((mapOf a).block, 8 * (mapOf a).cBlock)
  order : Two (o, n) ((mapOf a).order, 4 * (mapOf a).cDecl)
  arena : Two (o, n) ((mapOf a).arena, 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit)
  names : Two (o, n) (8192, 2482176)

/-- The five lie in the work region. -/
theorem five_in {a : CallArgs} (hok : ElOK a) : (mapOf a).decl + 32 * (mapOf a).cDecl ≤ Lof a ∧ (mapOf a).block + 8 * (mapOf a).cBlock ≤ Lof a ∧ (mapOf a).order + 4 * (mapOf a).cDecl ≤ Lof a ∧
    (mapOf a).arena + 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit ≤ Lof a ∧ 8192 + 2482176 ≤ Lof a := by
  have hM := (mapOf_is hok).ok
  have ins : ∀ s ∈ ConLecheX86.F2.Prove.F0.LayoutMap.areas (mapOf a), s.1 + s.2 ≤ Lof a := fun s hs => Nat.le_trans (hM.inside s hs) hM.endB_le
  exact ⟨ins ((mapOf a).decl, 32 * (mapOf a).cDecl) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]),
    ins ((mapOf a).block, 8 * (mapOf a).cBlock) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]),
    ins ((mapOf a).order, 4 * (mapOf a).cDecl) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]),
    ins ((mapOf a).arena, 2 ^ EL_UNIT_SHIFT * (mapOf a).arenaLimit) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.topAreas, List.mem_append, List.mem_cons, true_or, or_true]),
    Nat.le_trans (by decide) (show W_SMALL_MIN ≤ Lof a from hok)⟩

/-- The arena with the room behind its nodes lies in the work region. -/
theorem words_in {a : CallArgs} (hok : ElOK a) : (mapOf a).arena + 4 * (mapOf a).arenaWords ≤ Lof a :=
  Nat.le_trans (ConLecheX86.F2.Prove.F9.ClCheckCap.arena_words_endB (mapOf_is hok)) (mapOf_is hok).ok.endB_le

/-- **The stack's area touches none of the five**, in both maps. -/
theorem stack_beside {a : CallArgs} (hok : ElOK a) : Beside a W_STACK_LO ((mapOf a).stackHi - W_STACK_LO) := by
  have hf := stack_facts hok
  have h0 : W_STACK_LO + ((mapOf a).stackHi - W_STACK_LO) ≤ Lof a := by omega
  rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hf, -, -⟩
  · refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hf]; unfold Two; decide)
  · refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hf]; unfold Two; simp only [small]; first | exact Or.inl (by decide) | exact Or.inr (by decide))

/-- **A block beside the five lies in the first fold's part.** -/
theorem firstW_block [XHost] {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) {q : FrontGhost (MMi a).I} {fl : Nat} {old : Store}
    (hP : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (viewImg a q.g0).img.us.length (viewImg a q.g0).hs.length) (hfl : fl ≤ (viewImg a q.g0).img.us.length) {o n : Nat}
    (hs : Beside a o n) :
    ∀ j, j < n → firstW a q fl old (((Wof a).toNat + (o + j)) % 2 ^ 64) := by
  intro j hj
  obtain ⟨hn, t1, t2, t3, t4, t5⟩ := hs
  obtain ⟨d1, d2, d3, d4, d5⟩ := five_in hok
  refine ⟨?_, inBlock_wof a (by omega)⟩
  unfold firstQ
  rw [block_byte]
  refine ⟨?_, ?_, ?_, ?_, fun h => absurd h ?_⟩
  · rw [hP.db]; exact two_not hS t1 hn d1 hP.dlen hj
  · rw [hP.bb]; exact two_not hS t2 hn d2 hP.blen hj
  · rw [hP.ob]; exact two_not hS t3 hn d3 hP.olen hj
  · exact two_not hS t5 hn d5 (by have := hP.hlen; omega) hj
  · exact two_not hS t4 hn d4 (Nat.le_trans (Nat.mul_le_mul_left 4 hfl) hP.ulen) hj

/-- **The two units behind the arena's nodes lie in the part**, where the arena has room for them. -/
theorem firstW_units [XHost] {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) {q : FrontGhost (MMi a).I} {fl : Nat} {old : Store}
    (hP : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (viewImg a q.g0).img.us.length (viewImg a q.g0).hs.length)
    (hroom : 4 * fl + 8 ≤ 4 * (mapOf a).arenaWords) (hbe : ∀ o n, (mapOf a).arena ≤ o → o + n ≤ (mapOf a).arena + 4 * (mapOf a).arenaWords →
      Two (o, n) ((mapOf a).decl, 32 * (mapOf a).cDecl) ∧ Two (o, n) ((mapOf a).block, 8 * (mapOf a).cBlock) ∧ Two (o, n) ((mapOf a).order, 4 * (mapOf a).cDecl) ∧ Two (o, n) (8192, 2482176)) :
    ∀ j, j < 8 → firstW a q fl old (((Wof a).toNat + ((mapOf a).arena + 4 * fl + j)) % 2 ^ 64) := by
  intro j hj
  obtain ⟨d1, d2, d3, d4, d5⟩ := five_in hok
  obtain ⟨t1, t2, t3, t5⟩ := hbe ((mapOf a).arena + 4 * fl) 8 (by omega) (by omega)
  have hn : (mapOf a).arena + 4 * fl + 8 ≤ Lof a := by have := words_in hok; omega
  refine ⟨?_, inBlock_wof a (by omega)⟩
  unfold firstQ
  rw [block_byte]
  refine ⟨?_, ?_, ?_, ?_, fun h => absurd h ?_⟩
  · rw [hP.db]; exact two_not hS t1 hn d1 hP.dlen hj
  · rw [hP.bb]; exact two_not hS t2 hn d2 hP.blen hj
  · rw [hP.ob]; exact two_not hS t3 hn d3 hP.olen hj
  · exact two_not hS t5 hn d5 (by have := hP.hlen; omega) hj
  · exact two_not (o1 := (mapOf a).arena + 4 * fl) (n1 := 8) (o2 := (mapOf a).arena) (n2 := 4 * fl) hS (Or.inr (Nat.le_refl _)) hn (by omega) (Nat.le_refl _) hj

/-- The arena's blocks touch none of the four others. -/
theorem arena_beside {a : CallArgs} (hok : ElOK a) : ∀ o n, (mapOf a).arena ≤ o → o + n ≤ (mapOf a).arena + 4 * (mapOf a).arenaWords →
    Two (o, n) ((mapOf a).decl, 32 * (mapOf a).cDecl) ∧ Two (o, n) ((mapOf a).block, 8 * (mapOf a).cBlock) ∧ Two (o, n) ((mapOf a).order, 4 * (mapOf a).cDecl) ∧ Two (o, n) (8192, 2482176) := by
  intro o n h1 h2
  have sub : ∀ s, Two ((mapOf a).arena, 4 * (mapOf a).arenaWords) s → Two (o, n) s := fun s h => by
    unfold Two at h ⊢
    dsimp only at h ⊢
    omega
  clear h1 h2
  suffices h : Two ((mapOf a).arena, 4 * (mapOf a).arenaWords) ((mapOf a).decl, 32 * (mapOf a).cDecl) ∧ Two ((mapOf a).arena, 4 * (mapOf a).arenaWords) ((mapOf a).block, 8 * (mapOf a).cBlock) ∧
      Two ((mapOf a).arena, 4 * (mapOf a).arenaWords) ((mapOf a).order, 4 * (mapOf a).cDecl) ∧ Two ((mapOf a).arena, 4 * (mapOf a).arenaWords) (8192, 2482176) from
    ⟨sub _ h.1, sub _ h.2.1, sub _ h.2.2.1, sub _ h.2.2.2⟩
  clear sub
  rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hf, -, -⟩
  · rw [hf]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold Two; decide)
  · rw [hf]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold Two; simp only [small]; first | exact Or.inl (by decide) | exact Or.inr (by decide))

/-! ## The view at the narrow host -/

section View
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **The junction's view opened at its witness**, with a fact about the whole of it. -/
noncomputable def ViewAt [XHost] (a : CallArgs) (EQ : FrontGhost (MMi a).I → Prop) (q : FrontGhost (MMi a).I) : SepProp :=
  FrontAtQ (MMi a).I EQ a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) q ∗
    ConLecheX86.F2.Compose.Supply.XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)

/-- **The first fold's part at the witness `q`**: the floor at the arena's top, the state's store as the older one. -/
noncomputable abbrev part [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) : Nat → Prop := firstW a q (viewImg a q.g0).img.top (stOf a q.σ0)

/-- The witness at the narrow host. -/
noncomputable abbrev moved (X1 : XHost) (a : CallArgs) (q : FrontGhost (@MMi X1 a).I) : FrontGhost (@MMi (X1.narrow (@part X1 a q)) a).I :=
  ⟨q.σ0, rmap X1 (X1.narrow (@part X1 a q)) a q.g0 (@viewImg X1 a q.g0).img.top (@stOf X1 a q.σ0), q.rs, q.d, q.ob, q.os⟩

set_option maxRecDepth 8192 in
/-- **The view of the first fold at the host that writes the part alone.** -/
theorem narrow_view {X1 : XHost} (hX1 : FoldHostOK X1 code ro k0 k1 a) (hok : ElOK a) (hS : SliceOk a.work a.wlen) {hT : Heap} (hreg : ∀ x c, hT.phys x = some c → RegionCell code ro k0 k1 a x c)
    {E1 : FrontGhost (@MMi X1 a).I → Prop} {E2 : ∀ X2 : XHost, FrontGhost (@MMi X2 a).I → Prop} (hE1 : ∀ q, E1 q → @ERec2 X1 a q.g0)
    (hP : ∀ q, E1 q → Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (@viewImg X1 a q.g0).img.us.length (@viewImg X1 a q.g0).hs.length)
    (hE2 : ∀ q, E1 q → E2 _ (moved X1 a q)) (hV : exactly hT ⊢ (∃∗ q, @ViewAt X1 a E1 q) ∗ anyHeap) :
    ∃ q : FrontGhost (@MMi X1 a).I, (@MMi X1 a).I.P.front a.b a.pb = .ok (q.σ0, q.rs) ∧ E1 q ∧ ConLecheX86.Prove.Store.StoreImgOK2 (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img ∧
      (exactly hT ⊢ @ViewAt (X1.narrow (@part X1 a q)) a (E2 _) (moved X1 a q) ∗ anyHeap) := by
  obtain ⟨_, h2, hd, rfl, ⟨q, h3, h4, hd2, rfl, hF, hX⟩, ha⟩ := hV hT rfl
  have hs3 := supp_union_left (supp_union_left hreg)
  obtain ⟨hI, -⟩ := frontAtQ_img hF
  have hE : (@MMi X1 a).I.P.front a.b a.pb = .ok (q.σ0, q.rs) ∧ E1 q := by
    refine ⟨?_, ?_⟩
    · obtain ⟨h1, h2, -, -, ⟨-, ⟨hp, -⟩, -⟩, -⟩ := hF; exact hp
    · obtain ⟨h1, h2, -, -, ⟨-, -, hE⟩, -⟩ := hF; exact hE
  have key := frontAtQ_first (X1 := X1) (E1 := E1) (E2 := E2 (X1.narrow (@firstW X1 a q (@viewImg X1 a q.g0).img.top (@stOf X1 a q.σ0)))) hX1 hok hS (hE1 q) (hP q) (hE2 q) hF hs3 (Retie.self hI)
  refine ⟨q, hE.1, hE.2, hI, ?_⟩
  rintro _ rfl
  refine ⟨h3.union h4, h2, hd, rfl, ⟨h3, h4, hd2, rfl, ?_, hX⟩, ha⟩
  unfold part moved
  exact key

end View

/-! ## What the walk of the first fold asks of the host -/

/-- The length of the stack's area. -/
theorem stack_len {a : CallArgs} (hhL : (mapOf a).stackHi < Lof a) (h8 : W_STACK_LO + 8 ≤ (mapOf a).stackHi) (_et : (Wof a + BitVec.ofNat 64 (mapOf a).stackHi).toNat = (Wof a).toNat + (mapOf a).stackHi)
    (er : (Wof a + BitVec.ofNat 64 (mapOf a).stackHi - 8#64).toNat = (Wof a).toNat + (mapOf a).stackHi - 8) (el : (Wof a + BitVec.ofNat 64 W_STACK_LO).toNat = (Wof a).toNat + W_STACK_LO) :
    (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).toNat + 8 - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a).toNat = (mapOf a).stackHi - W_STACK_LO := by
  have e1 : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).toNat = (Wof a).toNat + (mapOf a).stackHi - 8 := er
  have e2 : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a).toNat = (Wof a).toNat + W_STACK_LO := el
  rw [e1, e2]
  generalize (Wof a).toNat = w
  generalize (mapOf a).stackHi = h at *
  generalize W_STACK_LO = l at *
  omega

/-- The word at the area's end. -/
theorem cell_of_area [XHost] {lo r : BitVec 64} (h : StackArea lo r) : WrOK r 8 := by
  obtain ⟨h1, h2, hw⟩ := h
  refine hw.within ?_
  have := r.isLt; have := lo.isLt
  rw [BitVec.toNat_sub]; omega

section Go
open ConLecheX86.F2.Compose.B (C R)
variable [Host] {k0 k1 : Nat} {a : CallArgs}

/-- **What `GoOK` asks at the narrow host**: the stack's area with the return cell, the lent table, the saves, and `cap_tiers`' access facts for the tiers `TI` and the arena `AI` of the parts.
`hTop`: the tiers' record of the arena's top is the state's; `hn`: the arena's units and the room behind them are the map's. -/
theorem narrow_facts {X1 : XHost} (hX1 : FoldHostOK X1 C R k0 k1 a) (hb : BootOK a) (hok : ElOK a) (hS : SliceOk a.work a.wlen) (htbl : @RdOK X1 ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    {q : FrontGhost (@MMi X1 a).I} (hfr : (@MMi X1 a).I.P.front a.b a.pb = .ok (q.σ0, q.rs)) (hI : ConLecheX86.Prove.Store.StoreImgOK2 (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img)
    (hP : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (@viewImg X1 a q.g0).img.us.length (@viewImg X1 a q.g0).hs.length)
    (sr : ConLecheX86.F2.Flush.Tiers.SecondRun) (E : ∀ b, (@MMi (X1.narrow (@part X1 a q)) b).I.G → Prop)
    (TI : ∀ b, ConLecheX86.F2.Prove.F9.ClCheckCap.TierI (@MMi (X1.narrow (@part X1 a q)) b).I) (XtO : ∀ b : CallArgs, BitVec 64 → BitVec 64 → (@MMi (X1.narrow (@part X1 a q)) b).I.P.St → (@MMi (X1.narrow (@part X1 a q)) b).I.G → SepProp)
    (AI : ∀ b, ConLecheX86.F2.Prove.F9.ClCheckCap.ArenaI (@MMi (X1.narrow (@part X1 a q)) b).I (TI b) (ConLecheX86.F2.Compose.Supply.XtM b) (XtO b))
    (hTop : ∀ σ, (TI a).topOf σ = (@stOf X1 a σ).top) (hn : (AI a).n ≤ (mapOf a).arenaWords) :
    @StackArea (X1.narrow (@part X1 a q)) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) ∧
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a).toNat + (ConLecheX86.Prove.F9.Decl.room + 80) ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).toNat ∧ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a).toNat % 16 = 0 ∧
      @WrOK (X1.narrow (@part X1 a q)) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) 8 ∧
      @RdOK (X1.narrow (@part X1 a q)) ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length) ∧ @RdOK (X1.narrow (@part X1 a q)) (Wof a) 56 ∧
      ∀ e : MachineData, e.regs.r14.toBitVec = Wof a → e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
        (@ConLecheX86.F2.Prove.F9.ClCheckCap.tiersCDE sr (X1.narrow (@part X1 a q)) (fun b => @MMi (X1.narrow (@part X1 a q)) b) TI _ _ AI ConLecheX86.F2.Prove.F9.ClCheck.ELM.B ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo E).acc a e := by
  have hX2 : FoldHostQ (X1.narrow (@part X1 a q)) (@part X1 a q) C R k0 k1 a := hX1.narrow
  obtain ⟨hsa, hrm, hal, -⟩ := @ConLecheX86.F2.Prove.F9.ClCheck.ELM.stk X1 a hb hok hS (fun j hj => hX1.2.2.2.1 j hj)
  have hfl : (@viewImg X1 a q.g0).img.top ≤ (@viewImg X1 a q.g0).img.us.length := by rw [hI.top, hI.arena.len]; exact hI.wf2.top_le
  have hblk : ∀ o n, Beside a o n → @WrOK (X1.narrow (@part X1 a q)) (Wof a + BitVec.ofNat 64 o) n := fun o n h => wrOK_wof_offQ hX2 h.inside (@firstW_block X1 a hS hok q _ (@stOf X1 a q.σ0) hP hfl _ _ h)
  have hzero : Wof a + BitVec.ofNat 64 0 = Wof a := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := free_apart hok (0, 4096) (by unfold freeRanges; exact List.mem_cons_self)
  have hSb : @WrOK (X1.narrow (@part X1 a q)) (Wof a) 4096 := by have := hblk 0 4096 ⟨z0, z1, z2, z3, z4, z5⟩; rwa [hzero] at this
  obtain ⟨hsl, h8, hhL, h16⟩ := stack_facts hok
  have hok' : W_SMALL_MIN ≤ Lof a := hok
  have c0 := ConLecheX86.F2.Model.Layout.W_STACK_LO.eq_1
  have c1 := ConLecheX86.F2.Model.Layout.C_STACK_SLACK.eq_1
  have c2 := ConLecheX86.F2.Model.Layout.W_SMALL_MIN.eq_1
  have hwn := (ConLecheX86.Prove.F9.ClCheck.wbase_aligned a.work a.wlen hS (by have := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work; simp only [Lof] at hok'; omega)).1
  have hL : (Wof a).toNat + Lof a ≤ 2 ^ 64 := by
    have hs' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
    have : (Wof a).toNat = a.work.toNat + (padOf a.work).toNat := hwn
    simp only [Lof] at hok' ⊢; omega
  obtain ⟨et, er, -, el⟩ := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stk_numsM (Wof a) (Lof a) (mapOf a).stackHi hL hhL (by omega) (by omega)
  have hW0 := hblk _ _ (stack_beside hok)
  have hlen := stack_len (a := a) hhL h8 et er el
  have ear : @StackArea (X1.narrow (@part X1 a q)) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64) :=
    ⟨hsa.1, hsa.2.1, by rw [hlen]; exact hW0⟩
  have hcell := @cell_of_area (X1.narrow (@part X1 a q)) _ _ ear
  refine ⟨ear, hrm, hal, hcell, fun j hj => htbl j hj, @RdOK.of_wr (X1.narrow (@part X1 a q)) _ _ (@WrOK.within (X1.narrow (@part X1 a q)) _ _ _ _ hSb (by rw [BitVec.sub_self]; decide)), ?_⟩
  intro e h14 h15 q' hq'
  obtain ⟨⟨hfp, -⟩, -, hPt, hroom⟩ := hq'
  have hσ : q'.1.σ0 = q.σ0 := by
    have h1 : (Except.ok (q.σ0, q.rs) : Except ConLecheX86.Model.Exit _) = .ok (q'.1.σ0, q'.1.rs) := hfr.symm.trans hfp.1
    exact (congrArg Prod.fst (Except.ok.inj h1)).symm
  refine ⟨?_, fun h1 h2 => ?_⟩
  · show @WrOK (X1.narrow (@part X1 a q)) e.regs.r14.toBitVec 4096
    rw [h14]; exact hSb
  · have hr := hroom h1 h2
    have hPe : ((TI a).tw (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q'.1.σ0 q'.1.g0).P = (@viewImg X1 a q.g0).img.top := by rw [hPt, hTop, hσ, hI.top]
    show @WrOK (X1.narrow (@part X1 a q)) (e.regs.r15.toBitVec + BitVec.ofNat 64 (4 * ((TI a).tw (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q'.1.σ0 q'.1.g0).P)) 8
    rw [hPe] at hr ⊢
    rw [h15]
    show @WrOK (X1.narrow (@part X1 a q)) (Wof a + BitVec.ofNat 64 (mapOf a).arena + BitVec.ofNat 64 (4 * (@viewImg X1 a q.g0).img.top)) 8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hin := words_in hok
    exact wrOK_wof_offQ hX2 (by omega) (@firstW_units X1 a hS hok q _ (@stOf X1 a q.σ0) hP (by omega) (arena_beside hok))

end Go

end ConLecheX86.F2.Again.Narrow
