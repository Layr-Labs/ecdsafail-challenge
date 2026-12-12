;;; secp256k1.lsp — Real-curve classical reference oracle.
;;;
;;; Loads secp256k1-ref.lsp (toy-7 curve definition stays put; only its
;;; curve constants are toy-specific, every primitive — mod-add, mod-sub,
;;; mod-mul, mod-pow, mod-inv, point-add, point-negate, on-curve? — runs
;;; curve-general). Layers real secp256k1 constants on top:
;;;
;;;   p (prime)  = 2²⁵⁶ − 2³² − 977 (decimal below; hex 0xFFFF…FC2F)
;;;   a, b       = 0, 7  → y² (y squared) = x³ (x cubed) + 7 mod p
;;;   G          = generator point (SEC2 / RFC 6979 §5)
;;;
;;; ─────────────────────────────────────────────────────────────
;;; TIER NOTE — PYTHON ONLY (Phase A).
;;; ─────────────────────────────────────────────────────────────
;;; secp256k1 arithmetic needs 256-bit integers. Lumbda's host-Python
;;; tier carries unbounded ints natively, so every primitive here
;;; works on Python. C tier caps fixnum at 48 bits; asm tier caps at
;;; 61 bits — neither can hold a 256-bit field element today. Phase B
;;; either adds a bignum runtime to C/asm or ports these primitives
;;; via a limb-array representation; until then, run secp256k1.lsp
;;; ONLY via:
;;;
;;;   lumbda --fast tests/unit/test-secp256k1-ref.lsp
;;;
;;; Invoking this file on C or asm tiers WILL truncate constants &
;;; produce silent garbage (no bignum overflow signal on those tiers).
;;; ─────────────────────────────────────────────────────────────

(load "lumbda/secp256k1-ref.lsp")

;;; ── upstream fixes landed ────────────────────────────────────
;;
;; Two lumbda-Python tier defects that previously forced workarounds
;; here are now fixed upstream in Lumbda:
;;
;; (1) `quotient` used `int(a / b)` (float division) which lost
;;     precision past 2^53, corrupting mod-pow on secp256k1's
;;     2^256 prime. Now uses Python integer division with R7RS
;;     truncate-toward-zero semantics. `big-quotient` shim retired —
;;     mod-pow / mod-inv inherit secp256k1-ref.lsp's definitions.
;;
;; (2) Reader silently coerced bare `'infinity` (and `'inf`, `'nan`)
;;     to IEEE specials via Python's float() accepting those words.
;;     Now restricted to proper R7RS spellings (+inf.0, -inf.0,
;;     +nan.0). 'infinity reads as a symbol. point-infinity /
;;     point-infinity? / point-negate overrides retired — inherited
;;     unchanged from secp256k1-ref.lsp.

;;; ── secp256k1 field prime ────────────────────────────────────
;;
;; p = 2²⁵⁶ − 2³² − 977
;;   = 0xFFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
;;     FFFFFFFF FFFFFFFF FFFFFFFE FFFFFC2F
;; Computed at load time so the algebraic form serves as cross-check.

(define secp256k1-p
  (- (- (expt 2 256) (expt 2 32)) 977))

;;; ── curve parameters ─────────────────────────────────────────
;;
;; Weierstrass form: y² = x³ + a·x + b mod p, with (a, b) = (0, 7).

(define curve-secp256k1
  (list 0 7 secp256k1-p))

;;; ── generator point G (SEC2 §2.4.1, RFC 6979 §5) ─────────────
;;
;; Gx hex (cross-check against any SEC2/RFC6979 reference):
;;   0x79BE667E F9DCBBAC 55A06295 CE870B07
;;     029BFCDB 2DCE28D9 59F2815B 16F81798
;; Gx dec:
;;   55066263022277343669578718895168534326250603453777594175500187360389116729240
;;
;; Gy hex:
;;   0x483ADA77 26A3C465 5DA4FBFC 0E1108A8
;;     FD17B448 A6855419 9C47D08F FB10D4B8
;; Gy dec:
;;   32670510020758816978083085130507043184471273380659243275938904335757337482424

(define secp256k1-Gx
  55066263022277343669578718895168534326250603453777594175500187360389116729240)

(define secp256k1-Gy
  32670510020758816978083085130507043184471273380659243275938904335757337482424)

(define secp256k1-G
  (point secp256k1-Gx secp256k1-Gy))

;;; ── known 2G, for cross-tier invariant checks ────────────────
;;
;; Computed once on the Python tier; baked here as a constant any
;; future C/asm bignum port must reproduce exactly. If a future
;; (point-add curve-secp256k1 secp256k1-G secp256k1-G) ever returns
;; something other than (point secp256k1-2Gx secp256k1-2Gy), that
;; tier's bignum layer carries a defect.
;;
;; 2G_x hex: 0xC6047F94 41ED7D6D 3045406E 95C07CD8
;;           5C778E4B 8CEF3CA7 ABAC09B9 5C709EE5
;; 2G_y hex: 0x1AE168FE A63DC339 A3C58419 466CEAEE
;;           F7F63265 3266D0E1 236431A9 50CFE52A

(define secp256k1-2Gx
  89565891926547004231252920425935692360644145829622209833684329913297188986597)

(define secp256k1-2Gy
  12158399299693830322967808612713398636155367887041628176798871954788371653930)

(define secp256k1-2G
  (point secp256k1-2Gx secp256k1-2Gy))
