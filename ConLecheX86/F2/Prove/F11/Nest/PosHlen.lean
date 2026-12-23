import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F11.HoleMHeap
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.PosHlen
open_if_ns ConLecheX86.Prove.F11.Nest.PosHlen
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos
open ConLecheX86.Prove.Exit (GiveUp)
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode

/-! ## Reading a word of a read-only word list -/

/-- A read-only word list around cell `j`, in the shape the side-goal search wants. -/
theorem wordsRO_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

private theorem addr_idx {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

private theorem addr_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

@[xside] theorem MemRd.of_wordsRO_low {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx hk hal]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO_low h

/-- A narrow load at a byte offset (not 0) inside a word of a read-only word list (`movl 4(%rbx), %ecx` on
`NC_NP`). -/
@[xside] theorem MemRd.of_wordsRO_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (_hnz : off % 8 ≠ 0)
    (hw : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [addr_at hk]
  rw [wordsRO_cell a ws _ hoff, sepConj_assoc] at h
  rw [← X86WP.Heap.wordOfBytes_bytesW64 _ _ _ hw]
  exact X86WP.Heap.MemRd.of_pts64RO_at h hw

theorem ix4_addr2 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (4 * (n + 2)) = a + idx * 4#64 + 8#64 := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hi]
  omega

/-! ## The model: the `.fvar` arm of `nestPosF2` -/

/-- An `anyM` whose test says `false` of every element says `false`. -/
theorem anyM_false {σ : Type} {α : Type} {f : α → AM σ Bool} {s : σ} : ∀ (xs : List α),
    (∀ a ∈ xs, f a s = .ok (false, s)) → xs.anyM f s = .ok (false, s) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro h
    have ha := h a (List.mem_cons_self ..)
    simp only [List.anyM, bind, StateT.bind, ha, Except.bind]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **The `.fvar` arm of `nestPosF2`**. -/
theorem nestPos_fvar {σ : Type} [inst : IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx}
    {fuel : Nat} {prog : List NestHole}
    {dep kb : Nat} {e w hd : Handle} {ns : NestState} {vw : NodeE} {i ty : Nat}
    {args : List Handle} {hl : NestHole} {s s1 : σ}
    (hw : whnf (σ := σ) mode fe checkFuel dep e s = .ok (w, s1))
    (hocc : nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) w s1 = .ok (true, s1))
    (hvw : (IndCtx.store s1).viewE? w = some vw) (hnp : ∀ a b, vw ≠ .forallE a b)
    (hargs : getAppArgs (σ := σ) coreWalkFuel w s1 = .ok (args, s1))
    (hhd : getAppFn (σ := σ) coreWalkFuel w s1 = .ok (hd, s1))
    (hvhd : (IndCtx.store s1).viewE? hd = some (.fvar i ty))
    (hhole : nestHoleAt ctx prog i = some hl)
    (hnone : ∀ a ∈ args, nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) a s1 = .ok (false, s1))
    (hlen : args.length = hl.nIdx) :
    nestPosF2 (σ := σ) mode fe ctx (fuel + 1) prog dep kb e ns s =
      .ok (((if i < ctx.hiAt 0 then
          (if kb == 0 then NestFieldKind.recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
        else .inProgress), w, ns), s1) := by
  have htag : tagOf (σ := σ) w s1 = .ok (ConLecheX86.Prove.F11.Dread.tagE vw, s1) :=
    ConLecheX86.Prove.F11.Dread.tagOf_run hvw
  have hview : view (σ := σ) hd s1 = .ok (NodeE.fvar i ty, s1) :=
    ConLecheX86.Prove.F11.WalkPureAux.view_run hvhd
  have htf : (ConLecheX86.Prove.F11.Dread.tagE vw == ETag.forallE) = false := by
    cases vw with
    | forallE a b => exact absurd rfl (hnp a b)
    | _ => rfl
  have hany : args.anyM (fun a => nestOcc (σ := σ) ctx.names ctx.nP (ctx.hiAt prog.length) a) s1 =
      .ok (false, s1) := anyM_false args hnone
  rw [nestPosF2]
  simp only [bind, StateT.bind, Except.bind, hw, hocc, Bool.not_true, Bool.false_eq_true, ite_false,
    htag, htf, hargs, hhd, hview, hhole, hany, hlen, beq_self_eq_true, ite_true]
  rfl

/-! ## The kind code: `shlq $8; orq $1` -/

/-- Bits that do not meet: an `or` is an add. -/
theorem or_disjoint {a b k : Nat} (hb : b < 2 ^ k) (ha : 2 ^ k ∣ a) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := ha
  exact (Nat.two_pow_add_eq_or_of_lt hb q).symm

/-- **The kind code the block builds**: `shlq $8, %rax; orq $b, %rax` at a target below `2 ^ 32` is
`nkCode`'s `b + tgt * 256` (`NK_SHIFT` = 8). -/
theorem shl8_or (v : BitVec 64) (b : Nat) (hb : b < 2 ^ 8) (hv : v.toNat < 2 ^ 32) :
    (v <<< (8 : Nat) ||| BitVec.ofNat 64 b).toNat = b + v.toNat * 2 ^ 8 := by
  have e1 : (v <<< (8 : Nat)).toNat = v.toNat * 2 ^ 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    or_disjoint (k := 8) hb ⟨v.toNat, by omega⟩]
  omega

variable (T : TierI) [XHost]

omit [XHost] in
/-- A give-up leaves any heap. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- **The spine buffer is an owned region** of the `bs` bytes the text took for it. -/
theorem spineBuf_region (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt)
    (hbs : q.bs = ConLecheX86.Prove.F11.Nest.Pos.round16 (4 * q.args.length)) (h64 : q.bs ≤ 2 ^ 64) :
    ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q ⊢ memRegion q.sp q.bs := by
  have h4 : 4 * q.args.length ≤ q.bs := by rw [hbs]; exact ConLecheX86.Prove.F11.Nest.Pos.le_round16 _
  have hsplit := memRegion_split q.sp (4 * q.args.length) (q.bs - 4 * q.args.length) (by omega)
  rw [show 4 * q.args.length + (q.bs - 4 * q.args.length) = q.bs by omega] at hsplit
  rw [ConLecheX86.Prove.F11.Nest.Pos.SpineBuf, hsplit]
  refine sepConj_mono_left ?_
  have h := ConLecheX86.Prove.F11.Rfv.HoleM.words32_region q.sp (q.args.map (BitVec.ofNat 32))
    (by rw [List.length_map]; omega)
  rwa [List.length_map] at h

/-- **The memory at `ib_nest_pos__hlen` is the memory at `ib_nest_pos__ret`** with the ghosts the model
answers with: the frame's nine slot words and the spine buffer go back to the stack area below the frame base,
and the state words are the state `ib_nest_pos` was handed (this arm changes none). -/
theorem posMem_retMem (x : IArgs T NPA) (t : MachineData) (ra : Int64) (R : SepProp) (u : Pos.WAt T)
    (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (fw : List (BitVec 64)) (hlen : fw.length = 9)
    (hbs : q.bs = ConLecheX86.Prove.F11.Nest.Pos.round16 (4 * q.args.length))
    (hsp : q.sp = t.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 q.bs)
    (hroom : x.lo.toNat + q.bs ≤ (t.regs.rsp.toBitVec - 104#64).toNat) :
    Pos.PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp ⊢
      Pos.RetMem T x t ra R x.a.ns u.x u.φ u.rt := by
  have hbs64 : q.bs < 2 ^ 64 := by
    have := (t.regs.rsp.toBitVec - 104#64).isLt; omega
  have hslot72 : ((t.regs.rsp.toBitVec - 104#64) ↦₆₄* fw) ⊢ memRegion (t.regs.rsp.toBitVec - 104#64) 72 := by
    have h := ConLecheX86.Prove.F11.Nest.Pos.words64_region (t.regs.rsp.toBitVec - 104#64) fw
      (by rw [hlen]; omega)
    rw [hlen, show 8 * 9 = 72 from rfl] at h
    exact h
  have hbuf := spineBuf_region q hbs (by omega)
  rw [Pos.PosMem, Pos.RetMem, Pos.PosRecs, nsOutR_def, ConLecheX86.Prove.F11.Nest.Pos.SlotW]
  rw [ConLecheX86.Prove.F11.Nest.Pos.bufSplit (lo := x.lo) (b := t.regs.rsp.toBitVec - 104#64) (bs := q.bs)
    hroom hbs64, ← hsp]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right
        (sepConj_mono hslot72 (sepConj_mono_right (sepConj_mono_left hbuf))))))))))) ?_
  xent

set_option maxHeartbeats 1000000 in
/-- **`ib_nest_pos__hlen`: the argument count and the field kind.** -/
theorem r_hlen' {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : Pos.WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx : Nat) (fw : List (BitVec 64)) :
    (Pos.cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hlen u q i nIdx fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hspok, hhdf, hhole, hoccok, hslot, hspslot, hnidx, hfix⟩ := hpre
  obtain ⟨ty, hview⟩ := hhdf
  obtain ⟨hl, hhl, hlnidx⟩ := hhole
  have hok : StoreImgOK2 u.σ.store u.x.img := hwok.rep.1
  obtain ⟨-, hfields, hhd2, hhdU, hhd32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hview
  have hi32 : i < 2 ^ 32 := ConLecheX86.Prove.F11.MentionsGo.fvar_idx_lt hok.wf hview
  obtain ⟨-, hty3⟩ := ConLecheX86.Prove.F11.echildF hok.wf hview
  have hty3' : @LE.le Nat _ (ty + 3) q.hd := hty3
  have hty32 : @LT.lt Nat _ ty (2 ^ 32) := by omega
  obtain ⟨hu2, -⟩ := ConLecheX86.Prove.Store.u64At_pack hfields hi32 hty32
  obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.1 hwok.live
  have hnp : ∀ a b : Handle, vw ≠ .forallE a b := by
    intro a b he
    exact hspok.notPi a b (he ▸ hvw)
  have hnP : x.a.ctx.nP ≤ i := by
    unfold nestHoleAt at hhl
    split at hhl
    · assumption
    · simp at hhl
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hregs.r14]; exact hfix.S
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hregs.r15]; exact hfix.B
  have hu6 : (Node.e (.fvar i ty)).units = 6 := rfl
  have hi2 : @LT.lt Nat _ (q.hd + 2) u.x.img.us.length := by omega
  have ha2 : x.B + BitVec.ofNat 64 (4 * (q.hd + 2)) =
      s.regs.r15.toBitVec + (fw.getD 6 0#64) * 4#64 + 8#64 := by
    rw [← h15]; exact ix4_addr2 _ _ _ hspslot.hd
  have hB : WrOK x.B (4 * u.x.img.us.length) := hwok.acc.1.2.1
  have hrdB : RdOK s.regs.r15.toBitVec (4 * u.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hB
  have hrdS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hwok.acc.1.1
  have hlen := hslot.len
  have hhd6 : (fw.getD 6 0#64).toNat = q.hd := hspslot.hd
  have hi2' : @LT.lt Nat _ ((fw.getD 6 0#64).toNat + 2) u.x.img.us.length := by omega
  have hnargs : (fw.getD 5 0#64).toNat = q.args.length := hspslot.nargs
  have hnidx' : (fw.getD 7 0#64).toNat = nIdx := hnidx
  have hkbw : (fw.getD 1 0#64).toNat = x.a.kb := hslot.kb
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have hn := hfix.need; have hc' := hfix.ndc; omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  simp only [Pos.PosMem, Pos.PosRecs, NctxFix, F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
    ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine ConLecheX86.Prove.F11.Nest.Pos.wpS_sepExists fun cw =>
    ConLecheX86.Prove.F11.Nest.Pos.wpS_pureL fun hcw => ?_
  have hrdC : RdOK s.regs.rbx.toBitVec 88 := by rw [hregs.rbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
  have hcwlen : cw.length = 11 := hcw.1
  rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2, ← hregs.rbx]
  have hAi : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).toNat = i :=
    ConLecheX86.Prove.Store.unit_val hu2 hi32
  have hBn : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
      x.a.ctx.nP := by
    rw [← hcw.2.2.1]; simp only [hi32, BitVec.toNat_setWidth]; omega
  have hCn : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat =
      x.a.ctx.names.length := by
    rw [← hcw.2.1]; simp only [ConLecheX86.Prove.F11.lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]; omega
  have hfuel : x.a.fuel = (fw.getD 0 0#64).toNat + 1 := hslot.fuel.symm
  have hnone : ∀ a ∈ q.args, @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP
      (x.a.ctx.hiAt x.a.prog.length) a u.σ = .ok (false, u.σ) := by
    intro a ha
    exact hoccok.none a (by rw [List.take_of_length_le (Nat.le_refl _)]; exact ha)
  have hmodel : q.args.length = nIdx →
      @nestPosF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.dep x.a.kb x.a.e x.a.ns x.σ =
        .ok ((((if i < x.a.ctx.hiAt 0 then
            (if x.a.kb == 0 then NestFieldKind.recursive (i - x.a.ctx.nP)
             else .reflexive (i - x.a.ctx.nP))
          else .inProgress)), u.w, x.a.ns), u.σ) := by
    intro hql
    have hvw' : (@IndCtx.store RState T.I u.σ).viewE? u.w = some vw := by
      rw [T.store_eq]; exact hvw
    have hview' : (@IndCtx.store RState T.I u.σ).viewE? q.hd = some (.fvar i ty) := by
      rw [T.store_eq]; exact hview
    rw [hfuel]
    exact nestPos_fvar (σ := RState) (inst := T.I) hwok.run hwok.occ hvw' hnp hspok.argsRun
      hspok.hdRun hview' hhl hnone (by rw [hlnidx]; exact hql)
  have hsum : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat =
      x.a.ctx.nP + x.a.ctx.names.length := by
    have h1 : x.a.ctx.nP < 2 ^ 32 := by
      rw [← hBn]; simp only [BitVec.toNat_setWidth]; omega
    have h2 := hfix.k32
    rw [BitVec.toNat_add, hBn, hCn, Nat.mod_eq_of_lt (by omega)]
  have hAC : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32) -
      BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
      i - x.a.ctx.nP := by
    have hlt64 := (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).isLt
    rw [BitVec.toNat_sub, hAi, hBn]
    omega
  have hlt_of : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = true →
      i < x.a.ctx.hiAt 0 := by
    intro h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    rw [hAi, hsum] at h
    simp only [NestCtx.hiAt]
    omega
  have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = u.w := by
    have hr13 := hregs.r13
    have hw32 := hwok.w32
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr13, Nat.mod_eq_of_lt hw32,
      Nat.mod_eq_of_lt (Nat.lt_trans hw32 (by omega))]
  have hmemret : Pos.PosMem T x t ra R u fw (ConLecheX86.Prove.F11.Nest.Pos.SpineBuf q) q.sp ⊢
      Pos.RetMem T x t ra R x.a.ns u.x u.φ u.rt :=
    posMem_retMem T x t ra R u q fw hlen hspok.bs hspok.sp
      (by have h1 := hfix.slack; have h2 := hspok.room; omega)
  have hcwb := hcw
  rw [← hregs.rbx] at hcwb
  have hnsroom : NsRoomOK x.a.ns u.rt := by
    have h1 := hfix.nsroom
    have h2 := hwok.rtle
    simp only [NsRoomOK] at h1 ⊢
    omega
  xrunH hk
  · xend
    exact ibKWC.out_end (T := T) (sig := npSig nd) (a := x) (t := t)
      (wpre := fun y : NPA => NsCells y.C y.ns) (w := nestW T (·.ns))
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      GiveUp.reject hregs.r14 hregs.r15 hregs.df hregs.kept (end_any hm (by xent))
  · have hq : fw.getD 5 0#64 = fw.getD 7 0#64 := by assumption
    have hult : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = false := by assumption
    have hq' : q.args.length = nIdx := by rw [← hnargs, ← hnidx', hq]
    have hge : ¬ i < x.a.ctx.hiAt 0 := by
      have h := hult
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      rw [hAi, hsum] at h
      simp only [NestCtx.hiAt]
      omega
    have hkind : (if i < x.a.ctx.hiAt 0 then
        (if x.a.kb == 0 then NestFieldKind.recursive (i - x.a.ctx.nP)
         else .reflexive (i - x.a.ctx.nP))
      else .inProgress) = NestFieldKind.inProgress := if_neg hge
    xcut (Pos.Cut.ret (T := T) (NestFieldKind.inProgress, u.w, x.a.ns) u.σ u.x u.φ u.rt)
    · exact ⟨⟨rfl, hrdx, hregs.rbp, hregs.r14, hregs.r15, hregs.df, hregs.kept⟩,
        ⟨by rw [← hkind]; exact hmodel hq', hwok.rep, hwok.geo, hwok.acc, hwok.ext, hwok.φle, hwok.ext_pk,
          hwok.rtle, hwok.room, hwok.live, hnsroom, hwok.env⟩, hfix⟩
    · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ hmemret) hm
      simp only [Pos.PosMem, Pos.PosRecs, NctxFix, F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
        ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp, ← hregs.rbx, memRegion_zero, emp_sepConj]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right cw (Entails.pure_right hcwb ?_)
      rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2]
      xnormt
      xent
    · simp only [Pos.posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; omega
  · have hq : fw.getD 5 0#64 = fw.getD 7 0#64 := by assumption
    have hult : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = true := by assumption
    have hkb : (fw.getD 1 0#64 == 0#64) = false := by assumption
    have hq' : q.args.length = nIdx := by rw [← hnargs, ← hnidx', hq]
    have hkbne : ¬ x.a.kb = 0 := by
      intro h0
      have hz : fw.getD 1 0#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [hkbw, h0]; rfl
      rw [hz] at hkb
      exact absurd hkb (by simp)
    have hkind : (if i < x.a.ctx.hiAt 0 then
        (if x.a.kb == 0 then NestFieldKind.recursive (i - x.a.ctx.nP)
         else .reflexive (i - x.a.ctx.nP))
      else .inProgress) = NestFieldKind.reflexive (i - x.a.ctx.nP) := by
      rw [if_pos (hlt_of hult), if_neg (by simp only [beq_iff_eq]; exact hkbne)]
    xcut (Pos.Cut.ret (T := T) (NestFieldKind.reflexive (i - x.a.ctx.nP), u.w, x.a.ns) u.σ u.x u.φ u.rt)
    · refine ⟨⟨?_, hrdx, hregs.rbp, hregs.r14, hregs.r15, hregs.df, hregs.kept⟩,
        ⟨by rw [← hkind]; exact hmodel hq', hwok.rep, hwok.geo, hwok.acc, hwok.ext, hwok.φle, hwok.ext_pk,
          hwok.rtle, hwok.room, hwok.live, hnsroom, hwok.env⟩, hfix⟩
      rw [show nkCode (NestFieldKind.reflexive (i - x.a.ctx.nP)) = 2 + (i - x.a.ctx.nP) * 2 ^ 8 from rfl,
        ← hAC]
      exact shl8_or _ 2 (by omega) (by rw [hAC]; omega)
    · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ hmemret) hm
      simp only [Pos.PosMem, Pos.PosRecs, NctxFix, F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
        ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp, ← hregs.rbx, memRegion_zero, emp_sepConj]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right cw (Entails.pure_right hcwb ?_)
      rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2]
      xnormt
      xent
    · simp only [Pos.posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; omega
  · have hq : fw.getD 5 0#64 = fw.getD 7 0#64 := by assumption
    have hult : (BitVec.setWidth 64 (u.x.img.us.getD (q.hd + 2) 0#32)).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = true := by assumption
    have hkb : fw.getD 1 0#64 = 0#64 := by assumption
    have hq' : q.args.length = nIdx := by rw [← hnargs, ← hnidx', hq]
    have hkb0 : x.a.kb = 0 := by rw [← hkbw, hkb]; rfl
    have hkind : (if i < x.a.ctx.hiAt 0 then
        (if x.a.kb == 0 then NestFieldKind.recursive (i - x.a.ctx.nP)
         else .reflexive (i - x.a.ctx.nP))
      else .inProgress) = NestFieldKind.recursive (i - x.a.ctx.nP) := by
      rw [if_pos (hlt_of hult), if_pos (by simp only [beq_iff_eq]; exact hkb0)]
    xcut (Pos.Cut.ret (T := T) (NestFieldKind.recursive (i - x.a.ctx.nP), u.w, x.a.ns) u.σ u.x u.φ u.rt)
    · refine ⟨⟨?_, hrdx, hregs.rbp, hregs.r14, hregs.r15, hregs.df, hregs.kept⟩,
        ⟨by rw [← hkind]; exact hmodel hq', hwok.rep, hwok.geo, hwok.acc, hwok.ext, hwok.φle, hwok.ext_pk,
          hwok.rtle, hwok.room, hwok.live, hnsroom, hwok.env⟩, hfix⟩
      rw [show nkCode (NestFieldKind.recursive (i - x.a.ctx.nP)) = 1 + (i - x.a.ctx.nP) * 2 ^ 8 from rfl,
        ← hAC]
      exact shl8_or _ 1 (by omega) (by rw [hAC]; omega)
    · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ hmemret) hm
      simp only [Pos.PosMem, Pos.PosRecs, NctxFix, F7.KCells, ConLecheX86.Prove.Store.StoreCells2,
        ConLecheX86.Prove.F11.Nest.Pos.SlotW, ← hregs.rbp, ← hregs.rbx, memRegion_zero, emp_sepConj]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine Entails.sepExists_right cw (Entails.pure_right hcwb ?_)
      rw [X86WP.Heap.WordList.words32_cell x.B u.x.img.us (q.hd + 2) hi2, ha2]
      xnormt
      xent
    · simp only [Pos.posMeas, lex, ConLecheX86.Prove.F11.Nest.Pos.mW]; omega

end ConLecheX86.F2.Prove.F11.Nest.PosHlen
