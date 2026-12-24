import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.F2.Prove.Store.FixMissRun2
import ConLecheX86.F2.Prove.Store.MkProjCode2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.GenNext2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.F2.Prove.Store.MkProjHdr2
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkProj
open_if_ns ConLecheX86.Prove.Store.MkProj ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

/-- The node of the call. -/
abbrev Args.node (x : Args) : Node := .e (.proj x.sn x.i x.e)
/-- The slot the probe is at after `d` steps. -/
abbrev Args.slotAt (x : Args) (d : Nat) : Nat := x.g.way x.node d

inductive Cut | entry | probe (d : Nat) | next (d : Nat) | miss (d : Nat)

/-- What holds at the probe head after `d` probes: every earlier probe met an occupied slot holding another
node. -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = x.sn ∧ s.regs.rdx.toBitVec = genW3 x.node ∧
  s.regs.r8.toBitVec = genW1 x.node ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.node) ∧
  s.regs.r9.toBitVec = x.g.base ∧
  s.regs.rax.toBitVec.toNat = 8 * x.slotAt d ∧ d < x.g.seqLen ∧ BitVec.setWidth 32 s.regs.rsi.toBitVec = up 0 d ∧
  (∀ e, e < d → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.node) ∧
  mkProjC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_proj" | .probe _ => "st_mk_proj__probe" | .next _ => "st_mk_proj__next" | .miss _ => "st_mk_proj__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkProjC.args x s ∧ mkProjC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => ProbeRegs x t d
    | .next d => fun s => ProbeRegs x t d s ∧ x.g.slot (x.slotAt d) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node
    | .miss d => fun s => ProbeRegs x t d s ∧ x.g.slot (x.slotAt d) = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkProjC.pre x t.noMem ∗ R))
    | .probe _ | .next _ | .miss _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => 2 * (x.g.seqLen - d) + 1
    | .next d => fun _ => 2 * (x.g.seqLen - d)
    | .miss _ => fun _ => 0

omit [XHost] in
/-- A handle that decodes as a name is live, at a name node. -/
theorem live_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

omit [XHost] in
/-- A live handle lies inside the arena and below `2^32`. -/
theorem kid_bound {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  have h5 := hok.limit
  omega

omit [XHost] in
/-- A name node's six units (header, word 1, the declaration word) lie inside the arena (a name node is not 12
bytes: its units are twice its three or more words). -/
theorem name_words {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeN h).isSome) : h + 6 ≤ img.us.length := by
  obtain ⟨v, hv⟩ := live_of_decodeN hd
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h3 : 6 ≤ ent.node.units := by
    rw [hev]; cases v <;> simp [Node.units, Node.small, Node.words]
  have h2 := hok.wf2.top_le
  have h5 := hok.arena.len
  simp only [Handle] at *
  omega

omit [XHost] in
/-- The key words in the registers: `rdx << 32 | rdi` and `rsi` as T_GEN's `genW1`, `genW3` of the node. -/
theorem proj_keys {x : Args} {di si dx : BitVec 64} (hdi : di.toNat = x.sn) (hsi : si.toNat = x.i)
    (hdx : dx.toNat = x.e) (hs : x.sn < 2 ^ 32) (he : x.e < 2 ^ 32) :
    dx <<< 32 ||| di = genW1 x.node ∧ si = genW3 x.node := by
  refine ⟨key_regs hdi hdx hs he, ?_⟩
  show si = BitVec.ofNat 64 x.i
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hsi]
  have := si.isLt
  omega

theorem mkProjC_pre (x : Args) (t : MachineData) :
    mkProjC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkProjC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨⟨hok, hg, hp⟩, hdw, hdn, hde, hdi, hsi, hdx⟩, hacc, hrs⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  have hG' : WrOK x.g.base (8 * x.g.n) := hG
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkProjC_pre]
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15]
  obtain ⟨-, hs32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeN hdn)
  obtain ⟨-, he32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hde)
  obtain ⟨hk1, hk3⟩ := proj_keys hdi hsi hdx hs32 he32
  have hH : (s.regs.rsi.toBitVec * 11400714819323198485#64 ^^^ (s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) ^^^
      11#64) * 11400714819323198485#64 = genH64 x.node := by
    rw [genH64_fix rfl, hk1, hk3]; rfl
  xrun hk
  rw [hH]
  xcut (.probe 0)
  · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hk3, hk1, hash32_reg rfl, rfl,
      hg.first_rax x.node, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 520 _), rfl, fun e he => absurd he (Nat.not_lt_zero e), hacc, hrs⟩
  · rw [h14, h15] at hm
    simp only [StoreCells2, HotCells, GenCells]
    xsep hm
  · show 2 * (x.g.seqLen - 0) + 1 < 2 ^ 64
    have := hg.seqLen_lt
    omega

omit [XHost] in
/-- A node with tag 11 is a `proj` node: four words. -/
theorem tag11_words {v : Node} (h : tagOf v = 11) : v.words = 4 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf, Node.words]

omit [XHost] in
/-- The tag byte compare at a unit: `setWidth 8 u = n` is `u % 256 = n`. -/
theorem tag8_iff {u : BitVec 32} {n : Nat} (hn : n < 2 ^ 8) :
    BitVec.setWidth 8 u = BitVec.ofNat 8 n ↔ u.toNat % 256 = n := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    simpa using h

/-- A return of `st_mk_proj`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (g' : GenImg) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkProj2 x.sn x.i x.e = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧
      GenOKx st' g' ∧ PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ [2], Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧ Pad02 x.img img' st.regs.rax.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    mkProjC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkProjC, GenMadePost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkProjC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (hs32 : x.sn < 2 ^ 32) (hi64 : x.i < 2 ^ 64) (he32 : x.e < 2 ^ 32) :
    (cuts x R ra t).Region (mkProjC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  have hG' : WrOK s.regs.r9.toBitVec (8 * x.g.n) := by rw [hr9]; exact hG
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr9]
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi8 : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  have hlenw : x.st.top ≤ x.img.us.length := by
    have := hok.wf.top_le; have := hok.wf.cap_le; have := hok.arena.len; omega
  have hh32 : hash32 x.node < 2 ^ 32 := hash32_lt _
  xstep 7
  ·
    have hz : x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 := by assumption
    xcut (.miss d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev,
        hacc, hrs⟩, ?_⟩
      show x.g.slots.getD (x.slotAt d) 0#64 = 0#64
      rw [← hi8]; exact hz
    · rw [h14, h15, hr9] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 0 < 2 * (x.g.seqLen - d) + 1
      omega
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi8, h0] at hnz; exact absurd hnz (by decide)
    have hlo : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
      refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inl fun he => ?_)
      rw [hr10] at hlo
      have : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
          BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 x.node)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hi8]
        unfold GenImg.slot at he
        rw [he, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hlo; simp at hlo
    xcut (.next d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hs, hne⟩
    · rw [h14, h15, hr9] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - d) < 2 * (x.g.seqLen - d) + 1
      omega
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi8, h0] at hnz; exact absurd hnz (by decide)
    obtain ⟨v', hv', hin', hh1, hhl, hhw, hlow⟩ := hg.occupied hok.wf hwl hs
    have hhd : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = x.g.hdl (x.slotAt d) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hi8]; rfl
    obtain ⟨ent', hent', hev'⟩ := node?_eq_some hv'
    have hspan := hok.wf2.span _ ent' hent'
    have hsm : v'.small = false := inGen_not_small2 hin'
    have hu4 : 4 ≤ v'.units := by
      have := gen_two_le_words v'; unfold Node.units; rw [hsm]; simp only [Bool.false_eq_true, ite_false]; omega
    have hlenu : x.img.us.length = x.st.cap := hok.arena.len
    have htopc := hok.wf2.top_le
    have hcap32 := hok.wf2.cap_le
    rw [hev'] at hspan
    obtain ⟨-, hspan⟩ := hspan
    simp only [Handle] at hspan
    have hW4 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 4 ≤ x.img.us.length := by
      rw [hhd]; omega
    have hW32 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat < 2 ^ 32 := by
      rw [hhd]; exact hhl
    have hhd' : x.g.hdl (x.slotAt d) = (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat := hhd.symm
    have hh :(x.g.slot (x.slotAt d)).toNat % 2 ^ 32 = hash32 x.node := by
      have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
      have := congrArg BitVec.toNat hlo
      simp only [BitVec.toNat_setWidth, hr10, BitVec.toNat_ofNat] at this
      rw [hi8] at this
      show (x.g.slots.getD (x.slotAt d) 0#64).toNat % 2 ^ 32 = hash32 x.node
      omega
    have aT : RdOK (s.regs.r15.toBitVec + (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) * 4#64) 1 := ConLecheX86.F2.Store.Given.acc_unit0 1 hB (by omega) (by omega)
    have a1 : RdOK (s.regs.r15.toBitVec + (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) * 4#64 + 8#64) 8 := ConLecheX86.F2.Store.Given.acc_unit 8 8 hB (by omega) (by omega)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32)) (us := x.img.us) (by xent) (by omega)) (fun rdT => ?_)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_w1U (a := s.regs.r15.toBitVec) (idx := (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32)) (us := x.img.us) (by xent) (by omega)) (fun rd1 => ?_)
    xstep 4
    ·
      have htg : (BitVec.setWidth 8 (x.img.us.getD (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) == 11#8) = false := by
        assumption
      rw [hhd] at htg
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
        refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inl fun he => ?_))
        have he' : (x.img.us.getD (x.g.hdl (x.slotAt d)) 0#32).toNat % 256 = 11 := (fld_hdrAt_tag _ _).symm.trans he
        have := (tag8_iff (n := 11) (by decide)).mpr he'
        rw [this] at htg; simp at htg
      xcut (.next d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hs, hne⟩
      · rw [h14, h15, hr9] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · show 2 * (x.g.seqLen - d) < 2 * (x.g.seqLen - d) + 1
        omega
    ·
      have hw1 : (u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 2) == s.regs.r8.toBitVec) = false := by
        assumption
      rw [hhd, hr8] at hw1
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
        refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inr (Or.inl fun he => ?_)))
        rw [he] at hw1; simp at hw1
      xcut (.next d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hs, hne⟩
      · rw [h14, h15, hr9] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · show 2 * (x.g.seqLen - d) < 2 * (x.g.seqLen - d) + 1
        omega
    ·
      have htg : BitVec.setWidth 8 (x.img.us.getD (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) = 11#8 := by
        assumption
      have hw1 : u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 2) = s.regs.r8.toBitVec := by
        assumption
      rw [hhd] at htg hw1
      rw [hr8] at hw1
      have htag : (x.img.us.getD (x.g.hdl (x.slotAt d)) 0#32).toNat % 256 = 11 := (tag8_iff (by decide)).mp htg
      have htag11 : fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = 11 := (fld_hdrAt_tag _ _).trans htag
      have h4 : v'.words = 4 := tag11_words ((tag_of_live2 hok.arena hv').symm.trans htag11)
      have hu8 : v'.units = 8 := by unfold Node.units; rw [hsm, h4]; rfl
      have hW8 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 8 ≤ x.img.us.length := by
        rw [hhd]; omega
      have hw3 : genKey3 x.node = true → u64At x.img.us (x.g.hdl (x.slotAt d) + 6) ≠ genW3 x.node →
          x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := fun hk3 hne3 =>
        hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inr (Or.inr ⟨hk3, hne3⟩)))
      clear rdT rd1
      have a3 : RdOK (s.regs.r15.toBitVec + (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) * 4#64 + 24#64) 8 := ConLecheX86.F2.Store.Given.acc_unit 24 8 hB (by omega) (by omega)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_w3U (a := s.regs.r15.toBitVec) (idx := (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32)) (us := x.img.us) (by xent) (by omega)) (fun rd3 => ?_)
      xrun hk
      ·
        have he3 : (u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 6) == s.regs.rdx.toBitVec) = false := by
          assumption
        rw [hhd, hdx] at he3
        have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node :=
          hw3 rfl (fun h => by rw [h] at he3; simp at he3)
        xcut (.next d)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hs, hne⟩
        · rw [h14, h15, hr9] at hm
          simp only [StoreCells2, HotCells, GenCells]
          xsep hm
        · show 2 * (x.g.seqLen - d) < 2 * (x.g.seqLen - d) + 1
          omega
      ·
        have he3 : u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 6) = s.regs.rdx.toBitVec := by
          assumption
        rw [hhd, hdx] at he3
        have hv := hg.hit_fix2 hok.wf hok.arena hp (v := x.node) rfl ⟨hs32, hi64, he32⟩ hwl hs hh htag11 hw1
          (fun _ => he3)
        have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = x.g.hdl (x.slotAt d) := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hhd]; omega
        have hlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat < x.img.top := by
          rw [hval, hok.top]; omega
        xend
        refine mk_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_⟩ ?_
        · show x.st.intern2 x.node = some ((BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat, x.st)
          rw [hval]; exact intern2_hit hok.wf hv
        · intro w _ hle
          exact absurd hle (Nat.not_le.mpr hlt)
        · intro hgt
          exact absurd hgt (Nat.lt_asymm hlt)
        · show m ⊨ _
          simp only [StoreCells2, HotCells, GenCells]
          rw [hsp, h14, h15, hr9] at hm
          xsep hm

/-- **One step of the path**: the count's carry, the next slot of the same home or the first of the next one. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hg : GenOKx x.st x.g) :
    (cuts x R ra t).Region (mkProjC.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hs, hne⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hd1 : d + 1 < x.g.seqLen := hg.next_lt' hs fun e he => (hprev e he).1
  have hprev1 : ∀ e, e < d + 1 → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.node := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev e h
    · have e' : e = d := by omega
      rw [e']; exact ⟨hs, hne⟩
  xrun hk
  ·
    obtain ⟨hc1, h16, hn⟩ := far_count hcn (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨X, hXe, hX⟩ := hg.far_rax (v := x.node) rfl hc1 h16 hn hdx hr8
    rw [hXe]
    clear hXe
    xcut (.probe (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hX, hd1, (cnt_reg _).trans hc1, hprev1, hacc, hrs⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 1 < 2 * (x.g.seqLen - d)
      omega
  ·
    obtain ⟨hc1, hn⟩ := stay_count hcn (by with_reducible assumption) (by with_reducible assumption)
    xcut (.probe (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hg.on_step hrax hn, hd1, (cnt_reg _).trans hc1, hprev1, hacc, hrs⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 1 < 2 * (x.g.seqLen - d)
      omega
  ·
    obtain ⟨hc1, hn⟩ := on_count hcn (by with_reducible assumption)
    xcut (.probe (d + 1))
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hg.on_step hrax hn, hd1, (cnt_reg _).trans hc1, hprev1, hacc, hrs⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 1 < 2 * (x.g.seqLen - d)
      omega

/-! ## The miss block -/

omit [XHost] in
/-- The slot word the miss block writes: the new handle in the high half, the hash in the low half. -/
theorem slot_word (v : Node) {h : Nat} (hh : h < 2 ^ 32) :
    BitVec.ofNat 64 h <<< 32 ||| BitVec.ofNat 64 (hash32 v) = slotWord v h := by
  have h32 := hash32_lt v
  unfold slotWord
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show hash32 v < 2 ^ 64 by omega)]
  have e := Nat.shiftLeft_add_eq_or_of_lt h32 h
  rw [Nat.shiftLeft_eq] at e ⊢
  rw [Nat.mod_eq_of_lt (show h * 2 ^ 32 < 2 ^ 64 by omega), ← e]
  have : h * 2 ^ 32 + hash32 v < 2 ^ 64 := by omega
  omega

omit [XHost] in
/-- The header word the miss block builds from the kid's header unit and the low unit of the name's decl word
(the text of `st_mk_proj`, mask `0xFFFF0F00`) is `hdrProj2` of their 64-bit views. -/
theorem hdrProj2_units (us : List (BitVec 32)) (e j : Nat) :
    hdrProj2 (hdrAt us e) (u64At us j) =
      BitVec.setWidth 64 ((us.getD e 0 &&& 4294905600#32 |||
          BitVec.setWidth 32 (BitVec.ofNat 8 (us.getD j 0 == 0#32).toNat) <<< 10 |||
          (if (61440#32).ult ((us.getD e 0 &&& 61440#32) + 4096#32) = true then 61440#32
            else (us.getD e 0 &&& 61440#32) + 4096#32)) ||| 11#32) := by
  have e1 : (hdrAt us e).setWidth 32 = us.getD e 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdrAt, BitVec.toNat_setWidth]
    have := (us.getD e 0).isLt
    omega
  have e2 : (u64At us j).setWidth 32 = us.getD j 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact u64At_low us j
  simp only [hdrProj2, nresB, hcProj, e1, e2]

set_option maxHeartbeats 2000000 in
/-- **The new node's four words**: the header `r11`, word 1 `r8`, word 2 zero, word 3 `rdx`, at unit `rcx`. -/
theorem wpS_projPut {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.rcx.toBitVec * 4#64) (4 * (us.length - u.regs.rcx.toBitVec.toNat))) (hl : us.length ≤ 2 ^ 32) (hc : u.regs.rcx.toBitVec.toNat + 8 ≤ us.length)
    (k : wpS rest Q E u (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
      ((((((((us.set u.regs.rcx.toBitVec.toNat (BitVec.extractLsb' 0 32 u.regs.r11.toBitVec)).set
        (u.regs.rcx.toBitVec.toNat + 1) (BitVec.extractLsb' 32 32 u.regs.r11.toBitVec)).set
        (u.regs.rcx.toBitVec.toNat + 2) (BitVec.extractLsb' 0 32 u.regs.r8.toBitVec)).set
        (u.regs.rcx.toBitVec.toNat + 2 + 1) (BitVec.extractLsb' 32 32 u.regs.r8.toBitVec)).set
        (u.regs.rcx.toBitVec.toNat + 4) 0#32).set (u.regs.rcx.toBitVec.toNat + 4 + 1) 0#32).set
        (u.regs.rcx.toBitVec.toNat + 6) (BitVec.extractLsb' 0 32 u.regs.rdx.toBitVec)).set
        (u.regs.rcx.toBitVec.toNat + 6 + 1) (BitVec.extractLsb' 32 32 u.regs.rdx.toBitVec)) ∗ F))) :
    wpS (⸨prog|
      movq %r11, 0(%r15,%rcx,4)
      movq %r8, 8(%r15,%rcx,4)
      movq $0, 16(%r15,%rcx,4)
      movq %rdx, 24(%r15,%rcx,4)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 4
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) k

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (hdw : DeclWordOK2 x.st x.img.us) (hdn : (x.st.decodeN x.sn).isSome) (hde : (x.st.decodeE x.e).isSome)
    (hs32 : x.sn < 2 ^ 32) (hi64 : x.i < 2 ^ 64) (he32 : x.e < 2 ^ 32)
    (hsnw : x.sn + 6 ≤ x.img.us.length) (hew : x.e < x.img.us.length) :
    (cuts x R ra t).Region (mkProjC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hr10, hr9, hrax, hd, hcn, hprev, hacc, hrs⟩, hz⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP0⟩, hG⟩ := id hacc
  have hG' : WrOK s.regs.r9.toBitVec (8 * x.g.n) := by rw [hr9]; exact hG
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr9]
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hr8e : (s.regs.r8.toBitVec >>> 32).toNat = x.e := by
    rw [hr8, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show (pack x.sn x.e).toNat / 2 ^ 32 = x.e
    rw [pack_toNat hs32 he32]; omega
  have he1 : (s.regs.r8.toBitVec >>> 32).toNat < x.img.us.length := by omega
  have he2 : s.regs.r8.toBitVec.toNat >>> 32 < x.img.us.length := by
    rw [← BitVec.toNat_ushiftRight]; exact he1
  have he3 : s.regs.r8.toBitVec.toNat / 2 ^ 32 < x.img.us.length := by
    rw [← Nat.shiftRight_eq_div_pow]; exact he2
  have hdi' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by omega
  have hdi'' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hdi4 : s.regs.rdi.toBitVec.toNat + 4 < x.img.us.length := by omega
  xstep 28
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  · have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hroom : (BitVec.ofNat 64 x.img.limit).ult (BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64) =
        false := by assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
    have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
    have hroom8 : x.img.top + x.img.top % 2 + 8 ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap
        | (rw [h15]; exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap)
    have hTP : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64) (4 * (x.img.us.length - (x.img.top + x.img.top % 2))) := by
      have h := hP0.2.unit (i := BitVec.ofNat 64 (x.img.top + x.img.top % 2)) (g := x.img.top + x.img.top % 2) (by rw [BitVec.toNat_ofNat]; omega) (Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by omega) hcap
      first | exact h | (rw [h15]; exact h)
    xstep 12
    rw [hplace]
    have hP : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_ofNat]; omega
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    refine wpS_projPut (F := ?FF) (by xent) (by simp only [List.length_set]; show WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64) (4 * (x.img.us.length - (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat)); rw [hP]; exact hTP) (by simp only [List.length_set]; exact hcap)
      (by simp only [List.length_set]; show (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat + 8 ≤ _; rw [hP]; exact hroom8) ?_
    dsimp only
    xrun hk
    xend
    have hpl : placeU x.img.top x.node = x.img.top + x.img.top % 2 := rfl
    have hplS : placeU x.st.top x.node = x.st.top + x.st.top % 2 := rfl
    have hun : x.node.units = 8 := rfl
    have hh32 : hash32 x.node < 2 ^ 32 := hash32_lt _
    have hwOK := HdrOK.or_high (hdrProj2_lt (hdrAt x.img.us x.e) (u64At x.img.us (x.sn + 4)))
      (hdrProj2_ok hok.arena (i := x.i) hde (hdw x.sn hdn)) (hash32 x.node) hh32
    have hfvrOK := FvrW.or_high (hdrProj2_lt (hdrAt x.img.us x.e) (u64At x.img.us (x.sn + 4)))
      (hdrProj2_fvr x.img.us (sn := x.sn) (i := x.i) x.e (u64At x.img.us (x.sn + 4))) (hash32 x.node) hh32
    have hz' : x.g.slot (x.g.way x.node d) = 0#64 := hz
    have hnz : ∀ e, e < d → x.g.slot (x.g.way x.node e) ≠ 0#64 := fun e he => (hprev e he).1
    have habs := hg.absent hok.wf (v := x.node) rfl rfl hz' (fun e he => (hprev e he).2)
    have hroom' : placeU x.st.top x.node + x.node.units ≤ x.st.cap := by
      rw [hplS, hun]; have := hok.top; have := hok.limit; omega
    have hlim : x.g.count < x.g.limit := by
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcnt
      omega
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_fix hok hg hp (v := x.node) rfl ⟨hdn, hde⟩
      (by show decide (x.i < 2 ^ 64) = true; exact decide_eq_true hi64) habs hroom' hwOK hfvrOK trivial hz' hnz hlim
    have hg'' : GenOKx st' (x.g.put (x.slotAt d) (slotWord x.node (x.img.top + x.img.top % 2))) := by
      rw [hok.top]; exact hg'
    have hrx : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat =
        x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    refine mk_ret st' (fixImg2 x.img x.node (hdrProj2 (hdrAt x.img.us x.e) (u64At x.img.us (x.sn + 4)) |||
        BitVec.ofNat 64 (hash32 x.node * 2 ^ 32)))
      (x.g.put (x.slotAt d) (slotWord x.node (x.img.top + x.img.top % 2)))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, hok', hg'', hp', Grow2.fix x.img x.node _ rfl, rfl, rfl, ?_, ?_⟩ ?_
    · show x.st.intern2 x.node =
        some ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat, st')
      rw [hrx, hok.top]; exact hint
    · intro w hw2 _
      simp only [List.mem_singleton] at hw2
      subst hw2
      show u64At (fixWs2 x.img.us x.img.top x.node _)
        ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat + 2 * 2) = 0
      rw [hrx, ← hpl]
      exact fixWs2_w2 (by rw [hpl]; omega)
    · intro hlt
      have hlt' : x.img.top < placeU x.img.top x.node := by rw [hpl, ← hrx]; exact hlt
      exact fixWs2_pad hlt' htl
    · show m ⊨ _
      have hi8 : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
      have h32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by omega
      have h9 : BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64 =
          BitVec.ofNat 64 (x.img.top + x.img.top % 2 + 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hc1 : BitVec.ofNat 64 x.g.count + 1#64 = BitVec.ofNat 64 (x.g.count + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have e3 : x.img.top + x.img.top % 2 + 2 + 1 = x.img.top + x.img.top % 2 + 3 := rfl
      have e5 : x.img.top + x.img.top % 2 + 4 + 1 = x.img.top + x.img.top % 2 + 5 := rfl
      have e7 : x.img.top + x.img.top % 2 + 6 + 1 = x.img.top + x.img.top % 2 + 7 := rfl
      have e10 : BitVec.ofNat 64 (hash32 x.node) <<< 32 = BitVec.ofNat 64 (hash32 x.node * 2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : hash32 x.node < 2 ^ 64)]
      rw [hT, hP, e3, e5, e7, hr8e, hdi, hr8, hdx, hi8, hr10, slot_word _ h32, e10, h9, hc1, hsp,
        h14, h15, hr9] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, Node.words, ite_true]
      rw [hpl, hun, hdrProj2_units]
      xsep hm

/-- **`st_mk_proj` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the three regions. -/
theorem mkProj_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨⟨hok, hg, hp⟩, hdw, hdn, hde, hdi, hsi, hdx⟩ := hargs
  obtain ⟨-, hs32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeN hdn)
  obtain ⟨hew, he32⟩ := kid_bound hok (ConLecheX86.Link.isSome_nodes_of_decodeE hde)
  have hi64 : x.i < 2 ^ 64 := by
    have := t.regs.rsi.toBitVec.isLt
    have e : t.regs.rsi.toBitVec.toNat = x.i := hsi
    omega
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe d => r_probe hk x R ra t d hok hg hp hs32 hi64 he32
         | .next d => r_next hk x R ra t d hg
         | .miss d => r_miss hk x R ra t d hok hg hp hdw hdn hde hs32 hi64 he32 (name_words hok hdn) hew)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨⟨hok, hg, hp⟩, hdw, hdn, hde, hdi, hsi, hdx⟩, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Store.MkProj
