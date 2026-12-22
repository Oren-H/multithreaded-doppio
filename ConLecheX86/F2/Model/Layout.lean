-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27) in part.
module

@[expose] public section

namespace ConLecheX86.F2.Model.Layout

def HEIGHT_FIELD : Nat := 61440
def S_STACK_LIMIT : Nat := 56
def S_FUEL : Nat := 64
def S_ARENA_TOP : Nat := 72
def S_ARENA_LIMIT : Nat := 80
def S_TAPP_BASE : Nat := 128
def S_TAPP_MASK : Nat := 136
def S_TAPP_SHIFT : Nat := 144
def S_TAPP_ROOM : Nat := 152
def S_TAPP_LIMIT : Nat := 160
def S_TLAM_BASE : Nat := 192
def S_TLAM_MASK : Nat := 200
def S_TLAM_SHIFT : Nat := 208
def S_TLAM_ROOM : Nat := 216
def S_TLAM_LIMIT : Nat := 224
def S_TPI_BASE : Nat := 256
def S_TPI_MASK : Nat := 264
def S_TPI_SHIFT : Nat := 272
def S_TPI_ROOM : Nat := 280
def S_TPI_LIMIT : Nat := 288
def S_BVAR_BASE : Nat := 384
def S_IR_TOP : Nat := 448
def S_IR_K : Nat := 456
def S_IR_ONE : Nat := 464
def S_SIZE : Nat := 4096
def S_TGEN_BASE : Nat := 320
def S_TGEN_MASK : Nat := 328
def S_TGEN_SHIFT : Nat := 336
def S_TGEN_LIMIT : Nat := 352
/-- bulk walk: S_IR_K << WM_KEY_K_SHIFT, the k part of inst_rev_go_m's memo key; written wherever S_IR_K is written for a memo walk [X10] -/
def S_IR_K48 : Nat := 3840
def S_ILIFT_TOP : Nat := 472
def S_ILIFT_K : Nat := 480
def S_WBASE : Nat := 512
def S_IN_LEN : Nat := 520
def S_OVL_GEN : Nat := 528
def S_OVL_N : Nat := 536
def S_OVLREC_TOP : Nat := 544
def S_XREC_TOP : Nat := 552
def S_XMAP_MASK : Nat := 560
def S_XMAP_SHIFT : Nat := 568
def S_XMAP_COUNT : Nat := 576
def S_XMAP_LIMIT : Nat := 584
def S_PAIR_MASK : Nat := 592
def S_PAIR_SHIFT : Nat := 600
def S_RULET_MASK : Nat := 608
def S_RULET_SHIFT : Nat := 616
def S_LEQV_MASK : Nat := 624
def S_LEQV_SHIFT : Nat := 632
def S_INST_MASK : Nat := 640
def S_INST_SHIFT : Nat := 648
def S_LOCAL_MASK : Nat := 656
def S_LOCAL_SHIFT : Nat := 664
def S_LIMB_TOP : Nat := 672
def S_XSTK_TOP : Nat := 680
def S_XSTK_LIMIT : Nat := 688
def S_LIT_RES : Nat := 704
def S_LIMB_BASE : Nat := 712
def S_LIMB_CAP : Nat := 720
def S_TAIL_BASE : Nat := 744
def S_LIST_BASE : Nat := 752
def S_LIST_TOP : Nat := 760
def S_LIST_LIMIT : Nat := 768
def S_IND_BASE : Nat := 776
def S_IND_TOP : Nat := 784
def S_IND_LIMIT : Nat := 792
def S_RULE_BASE : Nat := 800
def S_RULE_TOP : Nat := 808
def S_RULE_LIMIT : Nat := 816
def S_ORD_BASE : Nat := 824
def S_ORD_LIMIT : Nat := 832
def S_NMAP_BASE : Nat := 1024
def S_LMAP_BASE : Nat := 1032
def S_EMAP_BASE : Nat := 1040
def S_IDMAP_CAP : Nat := 1072
def S_DECL_BASE : Nat := 1080
def S_DECL_CAP : Nat := 1096
def S_BLOCK_BASE : Nat := 1112
def S_BLOCK_CAP : Nat := 1128
def S_ORDER_BASE : Nat := 1192
def W_S : Nat := 0
def W_BVAR : Nat := 3145728
def W_OVL : Nat := 4194304
def W_OVLMAP : Nat := 20971520
def W_OVLREC : Nat := 67108864
def W_STACK_LO : Nat := 1073741824
def W_STACK_HI : Nat := 5368709120
def W_XSTK : Nat := 5368709120
def W_LIMB : Nat := 7516192768
def W_RULET : Nat := 9663676416
def W_LEQV : Nat := 9932111872
def W_INST : Nat := 10200547328
def W_WALK : Nat := 10468982784
def W_LOCAL : Nat := 10485760000
def W_IB : Nat := 33285996544
def C_IB : Nat := 1073741824
def S_IB_BASE : Nat := 936
def S_IB_TOP : Nat := 944
def S_IB_LIMIT : Nat := 952
def W_PAIR : Nat := 10737418240
def W_DECL : Nat := 12884901888
def W_BLOCK : Nat := 21474836480
def W_ORDER : Nat := 30064771072
def W_TAIL : Nat := 31138512896
def W_INDBUF : Nat := 31406948352
def W_RULEBUF : Nat := 31675383808
def W_LISTBUF : Nat := 31943819264
def W_NMAP : Nat := 34359738368
def W_LMAP : Nat := 51539607552
def W_EMAP : Nat := 68719476736
def W_XREC : Nat := 85899345920
def W_XMAP : Nat := 103079215104
def W_ARENA : Nat := 137438953472
def W_TAPP : Nat := 171798691840
def W_TLAM : Nat := 188978561024
def W_TPI : Nat := 206158430208
def W_TGEN : Nat := 223338299392
def W_END : Nat := 283467841536
def C_STACK_SLACK : Nat := 1048576
def C_OVL : Nat := 1048576
def C_OVLREC : Nat := 201326592
def C_OVLMAP_LOG : Nat := 21
def C_XSTK : Nat := 2147483648
def C_LIMB : Nat := 2147483648
def C_DECL : Nat := 268435456
def C_BLOCK : Nat := 1073741824
def C_PBUF : Nat := 268435456
def C_IDMAP : Nat := 4294967296
def C_XREC : Nat := 536870912
def C_WALK_KINDS : Nat := 16
def C_WALK_BYTES : Nat := 1048576
def C_KFP_SHIFT : Nat := 16
def C_TAPP_KFP : Nat := 45875
def C_TLAM_KFP : Nat := 2949
def C_TPI_KFP : Nat := 2425
def C_TGEN_KFP : Nat := 2097
def C_TAPP_MINLOG : Nat := 28
def C_TLAM_MINLOG : Nat := 26
def C_TPI_MINLOG : Nat := 24
def C_TGEN_MINLOG : Nat := 23
def C_TINT_MAXLOG : Nat := 31
def C_XMAP_DIVLOG : Nat := 8
/-- XMAP smallest (A12D-FA1: was 16) [A12D-FA1] -/
def C_XMAP_MINLOG : Nat := 24
def C_XMAP_MAXLOG : Nat := 31
def C_PAIR_DIVLOG : Nat := 8
def C_PAIR_MINLOG : Nat := 12
def C_PAIR_MAXLOG : Nat := 26
def C_SIDE_DIVLOG : Nat := 10
def C_SIDE_MINLOG : Nat := 10
def C_SIDE_MAXLOG : Nat := 24
def S_IN : Nat := 1408
def S_PINS : Nat := 1416
def S_PINS_LEN : Nat := 1424
def S_HOISTIX_BASE : Nat := 1608
def S_STRBUF_BASE : Nat := 1616
def W_HOISTIX : Nat := 257698037760
def W_STRBUF : Nat := 32480690176
def W_ORD : Nat := 32749125632
def C_HOISTIX : Nat := 17179869184
def C_STRBUF : Nat := 268435456
def C_ORD : Nat := 67108864
def NF_OFF : Nat := 20
def NF_NUM_MASK : Nat := 31
/-- (A12: in 4-byte units) words of N_ANON and N_STR [A12] -/
def NW_NAME : Nat := 6
def S_PN_BASE : Nat := 840
def S_PN_SLOT : Nat := 864
def S_BIH : Nat := 8192
def C_BIH : Nat := 4096
def W_PN : Nat := 268435456
def C_PN : Nat := 8388608
def ARENA_TOP_INIT : Nat := 2
def S_XMAP_BASE : Nat := 880
def S_XREC_BASE : Nat := 888
def S_PAIR_BASE : Nat := 896
def S_RULET_BASE : Nat := 904
def S_LEQV_BASE : Nat := 912
def S_INST_BASE : Nat := 920
def S_WALK_BASE : Nat := 928
def S_WORK_LEN : Nat := 1208
def S_STACK_TOP : Nat := 1216
def S_SCR_BASE : Nat := 2048
def S_SCR_MARK : Nat := 2056
def S_TAPP_MARKR : Nat := 2064
def S_TLAM_MARKR : Nat := 2072
def S_TPI_MARKR : Nat := 2080
def S_TGEN_MARK : Nat := 2088
def S_FLUSH_N : Nat := 2096
def S_PROMO_TOP : Nat := 2104
def S_PROMO_LIMIT : Nat := 2112
def S_TAIL_LIMIT : Nat := 1224
def S_STRBUF_LIMIT : Nat := 1232
def S_EAGER : Nat := 1240
def W_ENV : Nat := 274877906944
def C_ENV : Nat := 8589934592
def S_ENV_BASE : Nat := 1248
def S_ENV_TOP : Nat := 1256
def S_ENV_LIMIT : Nat := 1264
def S_ENV_SCAN : Nat := 1272
def C_ARENA_WORDS : Nat := 4294967296
def EL_SH_HOT : Nat := 62
def EL_SH_GEN : Nat := 61
def EL_SH_SIDE : Nat := 60
def EL_SH_PAIR : Nat := 59
def EL_LG_HOT : Nat := 2
def EL_LG_GEN : Nat := 3
def EL_LG_SIDE : Nat := 4
def EL_LG_PAIR : Nat := 5
def EL_LOAD_SHIFT : Nat := 2
def EL_ENV_FIRST : Nat := 8
def EL_WORD_SHIFT : Nat := 3
def XR_SHIFT : Nat := 5
def XM_SLOT_BYTES : Nat := 8
def S_OVLREC_BASE : Nat := 1392
def S_OVL_BASE : Nat := 1400
def S_OVLMAP_BASE : Nat := 1448
/-- B, the arena's base address: cl_check loads r15 from this after entry_layout returns (rev 1: the immediate W' + W_ARENA). ENTRY (entry_layout): W' + W_ARENA (full map) or W' + W_ARENA_SM (small map) -/
def S_ARENA_B : Nat := 2144
/-- X-record indices allowed: a new X-record needs S_XREC_TOP < this (kr_x_put; rev 1: the immediate C_XREC). ENTRY (entry_layout): C_XREC or C_XREC_SM -/
def S_XREC_LIMIT : Nat := 2152
/-- bytes of HOISTIX at S_HOISTIX_BASE (pr_hoist's room; rev 1: the immediate C_HOISTIX). ENTRY (entry_layout): C_HOISTIX or C_HOISTIX_SM -/
def S_HOISTIX_BYTES : Nat := 2160
/-- bytes of each parser buffer TAIL, INDBUF, RULEBUF, LISTBUF (fr_parse's line test; rev 1: the immediate C_PBUF). ENTRY (entry_layout): C_PBUF or C_PBUF_SM -/
def S_PBUF_BYTES : Nat := 2168
/-- bytes of STRBUF (ps_str's tests; rev 1: the immediate C_STRBUF). ENTRY (entry_layout): C_STRBUF or C_STRBUF_SM -/
def S_STRBUF_BYTES : Nat := 2176
/-- 1 iff entry_layout laid out the small map; 0 = the full map (cap_tiers and drv_fold's boundary test read it). ENTRY (entry_layout): 0 or 1 -/
def S_SMALL : Nat := 2184
/-- least L (bytes past W') for the small map: below it entry_layout answers NO_CLAIM (cl_exhausted); at or above W_END the full map (A12D-FA1: was 10737418240) [A12D-FA1] -/
def W_SMALL_MIN : Nat := 14159970304
/-- small map: TAIL (320 MiB) -/
def W_TAIL_SM : Nat := 335544320
/-- small map: INDBUF (352 MiB) -/
def W_INDBUF_SM : Nat := 369098752
/-- small map: RULEBUF (384 MiB) -/
def W_RULEBUF_SM : Nat := 402653184
/-- small map: LISTBUF (416 MiB) -/
def W_LISTBUF_SM : Nat := 436207616
/-- small map: bytes of each parser buffer -/
def C_PBUF_SM : Nat := 33554432
/-- small map: STRBUF (448 MiB) -/
def W_STRBUF_SM : Nat := 469762048
/-- small map: STRBUF bytes (32 MiB) -/
def C_STRBUF_SM : Nat := 33554432
/-- small map: ORD (480 MiB) -/
def W_ORD_SM : Nat := 503316480
/-- small map: ORD bytes (16 MiB) -/
def C_ORD_SM : Nat := 16777216
/-- small map: RULET (512 MiB; 2^20 slots of 16 B) -/
def W_RULET_SM : Nat := 536870912
/-- small map: LEQV (528 MiB) -/
def W_LEQV_SM : Nat := 553648128
/-- small map: INST (544 MiB) -/
def W_INST_SM : Nat := 570425344
/-- small map: WALK (560 MiB; 16 kinds x C_WALK_BYTES) -/
def W_WALK_SM : Nat := 587202560
/-- small map: RULET, LEQV, INST largest (2^20 slots, 16 MiB each) -/
def C_SIDE_MAXLOG_SM : Nat := 20
/-- small map: explicit stacks (576 MiB) -/
def W_XSTK_SM : Nat := 603979776
def C_XSTK_SM : Nat := 134217728
/-- small map: DECL (704 MiB) -/
def W_DECL_SM : Nat := 738197504
def C_DECL_SM : Nat := 4194304
/-- small map: BLOCK (832 MiB) -/
def W_BLOCK_SM : Nat := 872415232
/-- small map: BLOCK words (4 M = 32 MiB) -/
def C_BLOCK_SM : Nat := 4194304
/-- small map: ORDER (864 MiB; C_DECL_SM u32 entries = 16 MiB) -/
def W_ORDER_SM : Nat := 905969664
/-- small map: ENV (880 MiB) -/
def W_ENV_SM : Nat := 922746880
def C_ENV_SM : Nat := 134217728
/-- small map: IB (1008 MiB) -/
def W_IB_SM : Nat := 1056964608
/-- small map: IB bytes -/
def C_IB_SM : Nat := 16777216
/-- small map: the call stack's top (2 GiB; W_STACK_LO stays 1 GiB) -/
def W_STACK_HI_SM : Nat := 2147483648
/-- small map: limb space (2 GiB) -/
def W_LIMB_SM : Nat := 2147483648
def C_LIMB_SM : Nat := 536871424
/-- small map: PAIR (2.5625 GiB) (A12D-FA1: was 2751463424) [A12D-FA1] -/
def W_PAIR_SM : Nat := 2751463424
/-- small map: PAIR largest (2^23 sets = 256 MiB) (A12D-FA1: was 23) [A12D-FA1] -/
def C_PAIR_MAXLOG_SM : Nat := 22
/-- small map: XMAP (2.8125 GiB) (A12D-FA1: was 3019898880) [A12D-FA1] -/
def W_XMAP_SM : Nat := 2885681152
/-- small map: XMAP largest (2^24 slots = 128 MiB; limit 2^23 X-records) (A12D-FA1: was 24) [A12D-FA1] -/
def C_XMAP_MAXLOG_SM : Nat := 25
def W_XREC_SM : Nat := 8589934592
/-- small map: X-record indices (2^23 records of 32 B = 256 MiB; index 0 = none) (A12D-FA1: was 8388608) [A12D-FA1] -/
def C_XREC_SM : Nat := 16777216
/-- small map: LOCAL memo T15 (2.9375 GiB, the X-records' rev-1 small place): at most 2^C_LOCAL_MAXLOG sets of 32 B = 128 MiB, up to W_TLAM_SM (A12D-FA1: was 3154116608) [A12D-FA1] -/
def W_LOCAL_SM : Nat := 3154116608
/-- small map: LBV (6.3125 GiB): C_LBV_BYTES, up to W_ARENA_SM (A12D-FA1: was 6777995264) [A12D-FA1] -/
def W_LBV_SM : Nat := 9126805504
/-- LBV bytes (2^22 slots of 16 B = 64 MiB; LBV_IDX_SHIFT 38 gives 26 bits of offset): cap_zero_side empties LBV at every flush [JOIN] -/
def C_LBV_BYTES : Nat := 67108864
/-- small map: T_LAM (3.0625 GiB) (A12D-FA1: was 3288334336) [A12D-FA1] -/
def W_TLAM_SM : Nat := 3221225472
/-- small map: T_PI (3.3125 GiB) (A12D-FA1: was 3556769792) [A12D-FA1] -/
def W_TPI_SM : Nat := 3489660928
/-- small map: T_GEN (3.5625 GiB) (A12D-FA1: was 3825205248) [A12D-FA1] -/
def W_TGEN_SM : Nat := 3758096384
/-- small map: T_APP (4.0625 GiB) (A12D-FA1: was 4362076160) [A12D-FA1] -/
def W_TAPP_SM : Nat := 4294967296
/-- small map: T_APP largest (2^29 slots of 4 B = 2 GiB) (A12D-FA1: was 29) [A12D-FA1] -/
def C_TAPP_MAXLOG_SM : Nat := 30
/-- small map: T_LAM largest (2^26 slots of 4 B) (A12D-FA1: was 26) [A12D-FA1] -/
def C_TLAM_MAXLOG_SM : Nat := 26
/-- small map: T_PI largest (2^26 slots of 4 B) (A12D-FA1: was 26) [A12D-FA1] -/
def C_TPI_MAXLOG_SM : Nat := 26
/-- small map: T_GEN largest (2^26 slots of 8 B) (A12D-FA1: was 26) [A12D-FA1] -/
def C_TGEN_MAXLOG_SM : Nat := 26
def W_ARENA_SM : Nat := 10267656192
/-- small map: entries per id map (2^27; the three maps lie at the arena's top end during the parse) -/
def C_IDMAP_SM : Nat := 134217728
/-- small map: HOISTIX bytes (256 MiB = 64 B per C_DECL_SM record, as rev 1), at the arena's top end during pr_prepare -/
def C_HOISTIX_SM : Nat := 268435456
/-- A, the arena's words in the chosen map (the arena is handles [0, A)): cap_tiers sets S_ARENA_LIMIT to it after the parse. ENTRY (entry_layout): C_ARENA_WORDS (full map) or min((L - W_ARENA_SM) >> 3, C_ARENA_WORDS) (small map; handles are u32) -/
def S_ARENA_END : Nat := 2192
def S_LOCAL_BASE : Nat := 1480
def C_LOCAL_DIVLOG : Nat := 8
def C_LOCAL_MINLOG : Nat := 12
def C_LOCAL_MAXLOG : Nat := 21
def S_LBV_BASE : Nat := 1488
def W_LBV : Nat := 10619977728
/-- T2M: address of slot 0 (8-byte slots handle32 | value32 << 32; 0 = empty; a used slot's handle is != 0). ENTRY (entry_layout): W' + W_T2M (full map) or W' + W_T2M_SM (small map) [VARIANT l2a-c1] -/
def S_T2M_BASE : Nat := 1496
/-- T2M: (capacity - 1) * 8 (probe step XM_SLOT_BYTES, wrap by this). ENTRY (entry_layout): (cap - 1) << EL_LG_GEN; full map cap = clamp(pow2_ceil(S_IN_LEN >> C_T2M_DIVLOG), 2^C_T2M_MINLOG, 2^C_T2M_MAXLOG), small map cap = 2^C_T2M_SM_LOG [VARIANT l2a-c1] -/
def S_T2M_MASK : Nat := 1504
/-- T2M: 61 - log2(capacity): start offset = ((h * HC_BIN) >> shift) & XM_SLOT_ALIGN (as XMAP; its low byte is read). ENTRY (entry_layout): EL_SH_GEN - log2 cap [VARIANT l2a-c1] -/
def S_T2M_SHIFT : Nat := 1512
/-- T2M occupied slots (kr_wcore_put adds 1 per new key; cap_zero_side := 0 at a flush). ENTRY: 0 (left at 0) [VARIANT l2a-c1] -/
def S_T2M_COUNT : Nat := 1520
/-- T2M slots allowed: cap - cap/4 (load bound 3/4, as D6; <= cap - 1, so an empty slot exists); at it a NEW key is not put (a memo: forget, never NO_CLAIM; an existing key is still overwritten). ENTRY (entry_layout): cap - (cap >> EL_LOAD_SHIFT) [VARIANT l2a-c1] -/
def S_T2M_LIMIT : Nat := 1528
/-- full map: T2M at 112 GiB, at most 2^C_T2M_MAXLOG x 8 bytes = 8 GiB (to 120 GiB), in the free 16 GiB between XMAP's end (W_XMAP + 2^C_XMAP_MAXLOG x 8 = 112 GiB) and W_ARENA (128 GiB); below W_END [VARIANT l2a-c1] -/
def W_T2M : Nat := 120259084288
/-- full map: T2M in_len / 128 slots [VARIANT l2a-c1] -/
def C_T2M_DIVLOG : Nat := 7
def C_T2M_MINLOG : Nat := 26
/-- full map: T2M largest (2^30 slots x 8 B = 8 GiB = the room up to 120 GiB; C_T2M_DIVLOG + this = 37 <= 47, entry_layout's clamp fact) [VARIANT l2a-c1] -/
def C_T2M_MAXLOG : Nat := 30
/-- small map: T2M at 6.375 GiB = W_LBV_SM + C_LBV_BYTES (the arena's place before l2a-c1): 2^C_T2M_SM_LOG slots x 8 B; the node arena follows it at W_T2M_SM + (XM_SLOT_BYTES << C_T2M_SM_LOG), computed by entry_layout (A12D-FA1: was 6845104128) [A12D-FA1] -/
def W_T2M_SM : Nat := 9193914368
def C_T2M_SM_LOG : Nat := 27
/-- T1M: address of slot 0 (8-byte slots handle32 | value32 << 32, as T2M): T1 of E_APP nodes [DIAGNOSTIC l2a-c1-t1m-diag] -/
def S_T1M_BASE : Nat := 1536
/-- T1M: (capacity - 1) * 8 [DIAGNOSTIC l2a-c1-t1m-diag] -/
def S_T1M_MASK : Nat := 1544
/-- T1M: 61 - log2(capacity) [DIAGNOSTIC l2a-c1-t1m-diag] -/
def S_T1M_SHIFT : Nat := 1552
/-- T1M occupied slots (kr_type_put adds 1 per new key; cap_zero_side := 0 at a flush) [DIAGNOSTIC l2a-c1-t1m-diag] -/
def S_T1M_COUNT : Nat := 1560
/-- T1M slots allowed: cap - cap/4; at it a NEW key is not put (forget) [DIAGNOSTIC l2a-c1-t1m-diag] -/
def S_T1M_LIMIT : Nat := 1568
/-- full map: T1M at 120 GiB, at most 2^C_T2M_MAXLOG x 8 bytes = 8 GiB (to W_ARENA = 128 GiB); sized as T2M [DIAGNOSTIC l2a-c1-t1m-diag] -/
def W_T1M : Nat := 128849018880
/-- small map: T1M 2^25 slots at W_T2M_SM (the lower half of T2M rev 2 room) (A12D-FA1: was 25) [A12D-FA1] -/
def C_T1M_SM_LOG : Nat := 26
/-- small map, DIAGNOSTIC: T2M itself 2^25 slots at W_T2M_SM2 (the upper half); the arena offset still uses C_T2M_SM_LOG [A12D-FA1] -/
def C_T2M_SM_SZLOG : Nat := 25
/-- small map, DIAGNOSTIC: T2M at W_T2M_SM + 2^25 x 8 (A12D-FA1: was 7113539584) [A12D-FA1] -/
def W_T2M_SM2 : Nat := 9730785280
/-- A12: E_APP / E_LAM / E_PI (12 bytes): the first child (f / binder type) at byte 4 [A12] -/
def OFF_B1 : Nat := 4
/-- A12: bytes -> arena units (4 bytes) in entry_layout [A12] -/
def EL_UNIT_SHIFT : Nat := 2
/-- T_APP: capacity - 1: wrap mask of a slot INDEX (st_mk_app only). ENTRY (entry_layout): S_TAPP_MASK >> EL_LG_HOT [X7] -/
def S_TAPP_MASKI : Nat := 2304
def S_TAPP_SHIFTI : Nat := 2312
/-- T_APP: the home range of a probe (a qword): slot index = high half of (key*C) * S_TAPP_CAP (st_mk_app's step m; the same index in inst_rev_m, inst_lparams and cap_rehash); a probe walks the whole ring of cap slots from there. ENTRY (entry_layout): S_TAPP_LIMIT = 13/16 cap on both maps [X7] -/
def S_TAPP_CAP : Nat := 2320
/-- the constant HEIGHT_FIELD (a dword) for st_mk_app's saturating height (cmoval from memory, step h; 12-byte form by l4-b). ENTRY (entry_layout): HEIGHT_FIELD [X7] -/
def S_HSAT : Nat := 2360
def S_IM_MASK : Nat := 3592
def S_IM_MASK2 : Nat := 3600
def S_IM_BASE2 : Nat := 3608
def W_LX : Nat := 301989888
def S_LX_BASE : Nat := 3632
def S_TLAM_MASKI : Nat := 2328
def S_TLAM_CAP : Nat := 2336
def S_TPI_MASKI : Nat := 2344
def S_TPI_CAP : Nat := 2352

end ConLecheX86.F2.Model.Layout
