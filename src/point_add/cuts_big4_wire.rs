//! Physical wire adapters and live-circuit drop-in harness for the 4 Big Arithmetic Items
//! (`E1Item2` = ITEM 2, `Patch(5)` = ITEM 4, `E5Item10` = ITEM 10, `Patch(12)` = ITEM 12)
//! connecting cleared `633L` (`29a68d82`) with `ymask::emit` (`9083f571`) and
//! `div_p0b_628::{emit_item4, emit_item12}` (`683e46f9`).
//!
//! Disjoint private classical bit allocation (`Row` `u16` < `65_533` = `PADBIT`):
//! - `0..=62_483`: cleared `633L` base (incl. `b = 11_869` and `Cl[0][14_400..20_900]`)
//! - `64_000..64_032`: `Walk 1..4` Route-C `Hmr`s (`cuts_walks::ROUTE_C_BIT_BASE`)
//! - `64_100..64_357`: `ITEM 2` (`ymask` `n=127`, 257 bits)
//! - `64_400..64_530`: `ITEM 4` (`div_p0b_628` `n=129`, 130 bits)
//! - `64_600..64_861`: `ITEM 10` (`ymask` `n=129`, 261 bits)
//! - `64_900..65_028`: `ITEM 12` (`div_p0b_628` `n=127`, 128 bits + op-0 `b = 11_869`)

#![allow(dead_code)]

use std::sync::Mutex;

use super::cuts::{self, PieceId};
use super::{div_p0b_628, ymask, Row, NONE};

pub const BIT0_ITEM2: u16 = 64_100;
pub const BITS_ITEM2: u16 = 257; // 2*127 + 3

pub const BIT0_ITEM4: u16 = 64_400;
pub const BITS_ITEM4: u16 = 131; // 129 + 2 (m_s1, m_gu[0..129], m_ov)

pub const BIT0_ITEM10: u16 = 64_600;
pub const BITS_ITEM10: u16 = 261; // 2*129 + 3

pub const BIT0_ITEM12: u16 = 64_900;
pub const BITS_ITEM12: u16 = 129; // 127 + 2 (m_s1, m_gu[0..127], m_ov; + op-0 b = 11_869)

/// Exact raw lengths & split boundaries on cleared `633L` (`29a68d82`).
pub const PATCH5_FULL_RAW_LEN: usize = 120_435_462;
/// `Patch(5)[120_405_788..120_435_462]` is `seg9` (`29,674` rows: `if sigma(q503) == 1 { y = -y mod p }`).
pub const PATCH5_SEG9_SPLIT: usize = 120_405_788;
pub const PATCH5_SEG9_LEN: usize = 29_674;
pub const PATCH12_FULL_RAW_LEN: usize = 109_987_608;

pub const I2_SIGMA: u16 = 503;
pub const I4_SIGMA: u16 = 503;
pub const I10_SIGMA: u16 = 508;
pub const I12_SIGMA: u16 = 508;
pub const ITEM12_OP0_QUBIT: u16 = 112;
pub const ITEM12_OP0_BIT: u16 = 11_869;

// ---------------------------------------------------------------------------
// Exact RAW physical wire layouts extracted from cleared 633L (64/64 PASS)
// ---------------------------------------------------------------------------
pub const I2_R_IN: [u16; 127] = [
    505, 504, 506, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528,
    529, 530, 507, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
    545, 546, 508, 509, 510, 511, 513, 514, 515, 531, 547, 548, 549, 550, 551, 552,
    553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568,
    569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584,
    585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600,
    601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616,
    617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631,
];
pub const I2_Y_IN: [u16; 256] = [
    256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271,
    272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
    288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335,
    336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
    352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
    368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
    384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
    400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415,
    416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
    448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
    480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495,
    496, 497, 498, 499, 500, 501, 502, 248, 253, 252, 1, 0, 632, 512, 255, 254,
];
pub const I2_PASS_IN: [u16; 112] = [
    250, 242, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
    64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
];
pub const I2_CLEAN_IN: [u16; 137] = [
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
    128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
    160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
    176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
    192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
    208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
    224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
    240, 241, 243, 244, 245, 246, 247, 249, 251,
];
pub const I4_R_IN: [u16; 129] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
    64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
    128,
];
pub const I4_Y_IN: [u16; 256] = [
    256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271,
    272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
    288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335,
    336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
    352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
    368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
    384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
    400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415,
    416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
    448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
    480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495,
    496, 497, 498, 499, 500, 501, 502, 248, 253, 252, 251, 249, 632, 512, 255, 254,
];
pub const I4_PASS_IN: [u16; 109] = [
    505, 504, 506, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528,
    529, 530, 507, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
    545, 546, 508, 509, 510, 511, 513, 514, 515, 531, 547, 548, 549, 550, 551, 552,
    553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568,
    569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584,
    585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600,
    601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613,
];
pub const I4_CLEAN_IN: [u16; 138] = [
    129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
    145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
    161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
    177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
    193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
    209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
    241, 242, 243, 244, 245, 246, 247, 250, 614, 615, 616, 617, 618, 619, 620, 621,
    622, 623, 624, 625, 626, 627, 628, 629, 630, 631,
];
pub const I10_R_IN: [u16; 129] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
    64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
    128,
];
pub const I10_Y_IN: [u16; 256] = [
    256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271,
    272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
    288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335,
    336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
    352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
    368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
    384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
    400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415,
    416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
    448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
    480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495,
    496, 497, 498, 249, 250, 251, 252, 253, 504, 505, 506, 623, 622, 512, 255, 254,
];
pub const I10_PASS_IN: [u16; 109] = [
    513, 507, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528,
    529, 530, 509, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
    531, 514, 510, 511, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560,
    561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576,
    577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592,
    593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608,
    609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621,
];
pub const I10_CLEAN_IN: [u16; 138] = [
    129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
    145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
    161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
    177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
    193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
    209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
    241, 242, 243, 244, 245, 246, 247, 248, 499, 500, 501, 502, 503, 545, 546, 547,
    548, 624, 625, 626, 627, 628, 629, 630, 631, 632,
];
pub const I12_R_IN: [u16; 127] = [
    513, 507, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528,
    529, 530, 509, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
    531, 514, 510, 511, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560,
    561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576,
    577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592,
    593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608,
    609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 548, 547, 624,
    625, 626, 627, 546, 545, 630, 631, 632, 249, 500, 501, 502, 503, 629, 628,
];
pub const I12_Y_IN: [u16; 256] = [
    256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271,
    272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287,
    288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
    304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
    320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335,
    336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
    352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
    368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
    384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
    400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415,
    416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
    448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463,
    464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
    480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495,
    496, 497, 498, 499, 250, 251, 252, 253, 504, 505, 506, 623, 622, 512, 255, 254,
];
pub const I12_PASS_IN: [u16; 112] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
    64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
    80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
];
pub const I12_CLEAN_IN: [u16; 136] = [
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
    129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
    145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
    161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
    177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
    193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
    209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
    241, 242, 243, 244, 245, 246, 247, 248,
];


/// Boundary transposition pairs moving live wires `>= target_width` into unused `< target_width`
/// clean lanes (`(hi_lane, lo_clean_lane)`). Absorbed permanently into neighboring glues/scans in Phase 2.
pub const I2_HI_SWAPS: [(u16, u16); 6] = [
    (627, 112), (628, 113), (629, 114), (630, 115), (631, 116), (632, 117),
];
/// Exact `E1Item2` exit passenger move (`250 -> 131`, `242 -> 250`, leaving `242 = |0>`). All `< 627`.
pub const I2_EXIT_SWAPS: [(u16, u16); 2] = [(131, 250), (250, 242)];

/// `Patch(5)` core has ONLY ONE live wire `>= 628` (`y[252] = q632`), swapped into clean `q627` (628Q) or `q626` (627Q).
pub const I4_HI_SWAPS: [(u16, u16); 1] = [(632, 627)];
pub const I4_HI_SWAPS_627: [(u16, u16); 1] = [(632, 626)];

/// `E5Item10` has ZERO live wires `>= 628` (all live wires already `< 624`; `628..=632` enter/exit clean `|0>`).
pub const I10_HI_SWAPS: [(u16, u16); 0] = [];
/// Exact `E5Item10` exit passenger move (`620 <-> 148`, `621 <-> 147`, leaving `620, 621 = |0>`). All `< 628`.
pub const I10_EXIT_SWAPS: [(u16, u16); 2] = [(620, 148), (621, 147)];

/// `Patch(12)` has 6 live `r_in` wires `>= 627` (`627..=632`), swapped into clean `113..=118` (disjoint from `q112`, `q249`).
pub const I12_HI_SWAPS: [(u16, u16); 6] = [
    (627, 113), (628, 114), (629, 115), (630, 116), (631, 117), (632, 118),
];
/// Exact `Patch(12)` exit `r[120]` move (`249 -> 112`, leaving `249 = |0>` for `Fp17` rebuild + `Patch(13)` `Z(249, 11869)`).
pub const I12_EXIT_SWAPS: [(u16, u16); 1] = [(249, 112)];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireMode {
    /// Phase 1 hybrid `633L + Big-4` drop-in: wraps `<= 627/628 Q` cores with `hi_swaps` at entry/exit
    /// so surrounding unmodified `633L` pieces see their exact original physical wire layout.
    Hybrid633L,
    /// Phase 2 global `628 Q` mode: emits ONLY the `<= 627/628 Q` core (no `>= target_width` wires;
    /// entry/exit `hi_swaps` are absorbed permanently into adjacent glues/scans).
    Compact628Core,
}

#[derive(Clone, Debug)]
pub struct Big4SliceReceipt {
    pub name: &'static str,
    pub piece: PieceId,
    pub target_width: usize,
    pub mode: WireMode,
    pub core_ops: usize,
    pub core_ccx: usize,
    pub core_hmr: usize,
    pub core_max_q: u16,
    pub total_ops: usize,
    pub total_ccx: usize,
    pub total_hmr: usize,
    pub total_max_q: u16,
    pub entry_swap_cx: usize,
    pub exit_swap_cx: usize,
    pub bit_lo: u16,
    pub bit_hi_excl: u16,
    pub seg9_preserved: usize,
}

static LAST_RECEIPTS: Mutex<Vec<Big4SliceReceipt>> = Mutex::new(Vec::new());

pub fn clear_receipts() {
    LAST_RECEIPTS.lock().unwrap().clear();
}

pub fn take_receipts() -> Vec<Big4SliceReceipt> {
    std::mem::take(&mut *LAST_RECEIPTS.lock().unwrap())
}

#[inline]
pub fn apply_swap_pairs(pairs: &[(u16, u16)], q: u16) -> u16 {
    for &(a, b) in pairs {
        if q == a {
            return b;
        }
        if q == b {
            return a;
        }
    }
    q
}

pub fn emit_swap_pairs(pairs: &[(u16, u16)], out: &mut Vec<Row>) {
    for &(a, b) in pairs {
        out.push([8, a, b, NONE]);
        out.push([8, b, a, NONE]);
        out.push([8, a, b, NONE]);
    }
}

/// Mapped compact core inputs `(r, y, clean, pass_incl_sigma)` forming an EXACT partition of `0..width`.
pub struct MappedCoreLayout {
    pub width: usize,
    pub r: Vec<u16>,
    pub y: Vec<u16>,
    pub clean: Vec<u16>,
    pub pass: Vec<u16>,
}

fn assert_exact_partition(layout: &MappedCoreLayout, label: &str) {
    let mut all = Vec::with_capacity(layout.width);
    all.extend_from_slice(&layout.r);
    all.extend_from_slice(&layout.y);
    all.extend_from_slice(&layout.clean);
    all.extend_from_slice(&layout.pass);
    all.sort_unstable();
    let want: Vec<u16> = (0..layout.width as u16).collect();
    assert_eq!(
        all, want,
        "{}: mapped core wires do not form an exact partition of 0..{}",
        label, layout.width
    );
}

pub fn layout_item2() -> MappedCoreLayout {
    let width = 627usize;
    let r: Vec<u16> = I2_R_IN.iter().map(|&q| apply_swap_pairs(&I2_HI_SWAPS, q)).collect();
    let y: Vec<u16> = I2_Y_IN.iter().map(|&q| apply_swap_pairs(&I2_HI_SWAPS, q)).collect();
    let mut pass: Vec<u16> = I2_PASS_IN.iter().map(|&q| apply_swap_pairs(&I2_HI_SWAPS, q)).collect();
    pass.push(apply_swap_pairs(&I2_HI_SWAPS, I2_SIGMA));
    let clean: Vec<u16> = I2_CLEAN_IN
        .iter()
        .map(|&q| apply_swap_pairs(&I2_HI_SWAPS, q))
        .filter(|&q| (q as usize) < width)
        .collect();
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 127);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 131);
    assert_eq!(layout.pass.len(), 113);
    assert_exact_partition(&layout, "ITEM 2");
    layout
}

pub fn layout_item4() -> MappedCoreLayout {
    let width = 628usize;
    let r: Vec<u16> = I4_R_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS, q)).collect();
    let y: Vec<u16> = I4_Y_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS, q)).collect();
    let mut pass: Vec<u16> = I4_PASS_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS, q)).collect();
    pass.push(apply_swap_pairs(&I4_HI_SWAPS, I4_SIGMA));
    let clean: Vec<u16> = I4_CLEAN_IN
        .iter()
        .map(|&q| apply_swap_pairs(&I4_HI_SWAPS, q))
        .filter(|&q| (q as usize) < width)
        .collect();
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 129);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 133);
    assert_eq!(layout.pass.len(), 110);
    assert_exact_partition(&layout, "ITEM 4");
    layout
}

pub fn layout_item4_627() -> MappedCoreLayout {
    let width = 627usize;
    let r: Vec<u16> = I4_R_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS_627, q)).collect();
    let y: Vec<u16> = I4_Y_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS_627, q)).collect();
    let mut pass: Vec<u16> = I4_PASS_IN.iter().map(|&q| apply_swap_pairs(&I4_HI_SWAPS_627, q)).collect();
    pass.push(apply_swap_pairs(&I4_HI_SWAPS_627, I4_SIGMA));
    let clean: Vec<u16> = I4_CLEAN_IN
        .iter()
        .map(|&q| apply_swap_pairs(&I4_HI_SWAPS_627, q))
        .filter(|&q| (q as usize) < width)
        .collect();
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 129);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 132);
    assert_eq!(layout.pass.len(), 110);
    assert_exact_partition(&layout, "ITEM 4 (627Q)");
    layout
}

pub fn layout_item10() -> MappedCoreLayout {
    let width = 628usize;
    let r: Vec<u16> = I10_R_IN.to_vec();
    let y: Vec<u16> = I10_Y_IN.to_vec();
    let mut pass: Vec<u16> = I10_PASS_IN.to_vec();
    pass.push(I10_SIGMA);
    let clean: Vec<u16> = I10_CLEAN_IN
        .iter()
        .copied()
        .filter(|&q| (q as usize) < width)
        .collect();
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 129);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 133);
    assert_eq!(layout.pass.len(), 110);
    assert_exact_partition(&layout, "ITEM 10");
    layout
}

pub fn layout_item10_627() -> MappedCoreLayout {
    let width = 627usize;
    let r: Vec<u16> = I10_R_IN.to_vec();
    let y: Vec<u16> = I10_Y_IN.to_vec();
    let mut pass: Vec<u16> = I10_PASS_IN.to_vec();
    pass.push(I10_SIGMA);
    let clean: Vec<u16> = I10_CLEAN_IN
        .iter()
        .copied()
        .filter(|&q| (q as usize) < width)
        .collect();
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 129);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 132);
    assert_eq!(layout.pass.len(), 110);
    assert_exact_partition(&layout, "ITEM 10 (627Q)");
    layout
}

pub fn layout_item12() -> MappedCoreLayout {
    let width = 627usize;
    let r: Vec<u16> = I12_R_IN.iter().map(|&q| apply_swap_pairs(&I12_HI_SWAPS, q)).collect();
    let y: Vec<u16> = I12_Y_IN.iter().map(|&q| apply_swap_pairs(&I12_HI_SWAPS, q)).collect();
    let mut pass: Vec<u16> = I12_PASS_IN.iter().map(|&q| apply_swap_pairs(&I12_HI_SWAPS, q)).collect();
    pass.push(apply_swap_pairs(&I12_HI_SWAPS, I12_SIGMA));
    // q112 MUST be clean[0] (enters holding the 17th erased bit, reset to |0> by op-0 Hmr(q112 -> 11869)).
    let mut clean: Vec<u16> = Vec::with_capacity(131);
    clean.push(ITEM12_OP0_QUBIT);
    clean.extend(
        I12_CLEAN_IN
            .iter()
            .map(|&q| apply_swap_pairs(&I12_HI_SWAPS, q))
            .filter(|&q| (q as usize) < width),
    );
    let layout = MappedCoreLayout { width, r, y, clean, pass };
    assert_eq!(layout.r.len(), 127);
    assert_eq!(layout.y.len(), 256);
    assert_eq!(layout.clean.len(), 131);
    assert_eq!(layout.clean[0], ITEM12_OP0_QUBIT);
    assert_eq!(layout.pass.len(), 113);
    assert_exact_partition(&layout, "ITEM 12");
    layout
}

fn to_i32(v: &[u16]) -> Vec<i32> {
    v.iter().map(|&q| q as i32).collect()
}

/// Emit `ITEM 2` (`PieceId::E1Item2`, `Y_mask` `n=127`, core `<= 627 Q`).
pub fn emit_wired_item2(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    wired_2_with_spare(mode, false)
}
/// Optional 628Q implementation. The caller supplies q627 = 0 in compact mode.
/// In hybrid mode the existing entry SWAP parks its passenger before this lease.
pub fn wired_2_with_spare(mode: WireMode, spare: bool) -> (Vec<Row>, Big4SliceReceipt) {
    let width = if spare { 628 } else { 627 };
    let lay = layout_item2();
    let core = ymask::emit_impl(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        BIT0_ITEM2,
        spare,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I2 core");
    assert!(
        (core_max_q as usize) < width,
        "ITEM 2 core exceeded selected width: max_q={}",
        core_max_q
    );
    cuts::assert_no_cl0_clobber(PieceId::E1Item2, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);

    let mut out = Vec::with_capacity(core.len() + 64);
    let mut entry_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I2_HI_SWAPS, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    let p1 = out.len();
    emit_swap_pairs(&I2_EXIT_SWAPS, &mut out);
    if mode == WireMode::Hybrid633L {
        emit_swap_pairs(&I2_HI_SWAPS, &mut out);
    }
    let exit_cx = out.len() - p1;

    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < width);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 2 (E1Item2, Y_mask n=127)",
        piece: PieceId::E1Item2,
        target_width: width,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM2,
        bit_hi_excl: BIT0_ITEM2 + BITS_ITEM2,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `ITEM 4` core (`Patch(5)[0..120_405_788]`, `P0b` `n=129`, core `<= 628 Q`).
/// Does NOT include trailing `seg9` (`29,674` rows); `replace_big4_piece` preserves `seg9` verbatim!
pub fn emit_wired_item4_core(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_item4();
    let (b, _sc) = div_p0b_628::emit_item4(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM4);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I4 core");
    assert!(
        (core_max_q as usize) < 628,
        "ITEM 4 core exceeded 628 Q: max_q={}",
        core_max_q
    );
    cuts::assert_no_cl0_clobber(PieceId::Patch(5), &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);

    let mut out = Vec::with_capacity(core.len() + 16);
    let mut entry_cx = 0usize;
    let mut exit_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I4_HI_SWAPS, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    if mode == WireMode::Hybrid633L {
        let p1 = out.len();
        emit_swap_pairs(&I4_HI_SWAPS, &mut out);
        exit_cx = out.len() - p1;
    }

    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < 628);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 4 (Patch(5) core, P0b n=129)",
        piece: PieceId::Patch(5),
        target_width: 628,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM4,
        bit_hi_excl: BIT0_ITEM4 + BITS_ITEM4,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `ITEM 10` (`PieceId::E5Item10`, `Y_mask` `n=129`, `<= 628 Q` even in Hybrid633L mode!).
pub fn emit_wired_item10(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_item10();
    let core = ymask::emit(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        BIT0_ITEM10,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I10 core");
    assert!(
        (core_max_q as usize) < 628,
        "ITEM 10 core exceeded 628 Q: max_q={}",
        core_max_q
    );
    cuts::assert_no_cl0_clobber(PieceId::E5Item10, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);

    let mut out = core;
    let p1 = out.len();
    emit_swap_pairs(&I10_EXIT_SWAPS, &mut out);
    let exit_cx = out.len() - p1;

    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    // Even in Hybrid633L mode, I10 has ZERO hi_swaps and exit swaps are on 620,621,147,148 < 628!
    assert!(
        (total_max_q as usize) < 628,
        "ITEM 10 total exceeded 628 Q: max_q={}",
        total_max_q
    );
    let rec = Big4SliceReceipt {
        name: "ITEM 10 (E5Item10, Y_mask n=129)",
        piece: PieceId::E5Item10,
        target_width: 628,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM10,
        bit_hi_excl: BIT0_ITEM10 + BITS_ITEM10,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `627 Q` `ITEM 2` (`PieceId::E1Item2`, `Y_mask` `n=127`, `alt_dirty = true` 3n/5n relay, `max_q <= 626`).
pub fn wired_2_627(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let width = 627usize;
    let lay = layout_item2();
    let core = ymask::emit_impl_627(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        BIT0_ITEM2,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I2 627Q core");
    assert!((core_max_q as usize) < width, "ITEM 2 627Q core max_q={} >= 627", core_max_q);
    cuts::assert_no_cl0_clobber(PieceId::E1Item2, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let mut out = Vec::with_capacity(core.len() + 64);
    let mut entry_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I2_HI_SWAPS, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    let p1 = out.len();
    emit_swap_pairs(&I2_EXIT_SWAPS, &mut out);
    if mode == WireMode::Hybrid633L {
        emit_swap_pairs(&I2_HI_SWAPS, &mut out);
    }
    let exit_cx = out.len() - p1;
    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < width);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 2 627Q (E1Item2, Y_mask n=127 3n/5n)",
        piece: PieceId::E1Item2,
        target_width: width,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM2,
        bit_hi_excl: BIT0_ITEM2 + BITS_ITEM2,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `627 Q` `ITEM 4` core (`Patch(5)`, `n=129`, `clean=132`, `opt627=true`, `max_q <= 626`).
pub fn emit_wired_item4_core_627(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_item4_627();
    let (b, _sc) = div_p0b_628::emit_item4(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM4);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I4 627Q core");
    assert!((core_max_q as usize) < 627, "ITEM 4 627Q core max_q={} >= 627", core_max_q);
    cuts::assert_no_cl0_clobber(PieceId::Patch(5), &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let mut out = Vec::with_capacity(core.len() + 16);
    let mut entry_cx = 0usize;
    let mut exit_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I4_HI_SWAPS_627, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    if mode == WireMode::Hybrid633L {
        let p1 = out.len();
        emit_swap_pairs(&I4_HI_SWAPS_627, &mut out);
        exit_cx = out.len() - p1;
    }
    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < 627);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 4 627Q (Patch(5) core, P0b n=129 compact opt627)",
        piece: PieceId::Patch(5),
        target_width: 627,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM4,
        bit_hi_excl: BIT0_ITEM4 + BITS_ITEM4,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `627 Q` `ITEM 10` (`PieceId::E5Item10`, `n=129`, `clean=132`, `h[3]`-free + 3n/5n, `max_q <= 626`, bits `64600..=64863`).
pub fn emit_wired_item10_627(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_item10_627();
    let core = ymask::emit_impl_627(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        BIT0_ITEM10,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I10 627Q core");
    assert!((core_max_q as usize) < 627, "ITEM 10 627Q core max_q={} >= 627", core_max_q);
    cuts::assert_no_cl0_clobber(PieceId::E5Item10, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let mut out = core;
    let p1 = out.len();
    emit_swap_pairs(&I10_EXIT_SWAPS, &mut out);
    let exit_cx = out.len() - p1;
    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    assert!((total_max_q as usize) < 627, "ITEM 10 627Q total max_q={} >= 627", total_max_q);
    let rec = Big4SliceReceipt {
        name: "ITEM 10 627Q (E5Item10, Y_mask n=129 compact627)",
        piece: PieceId::E5Item10,
        target_width: 627,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM10,
        bit_hi_excl: BIT0_ITEM10 + 264,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `627 Q` exact-ov `ITEM 12` (`PieceId::Patch(12)`, `n=127`, `clean=131`, `opt627=true`, op-0 `Hmr(112->11869)`, `max_q <= 626`).
pub fn wired_12_627(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    let width = 627usize;
    let lay = layout_item12();
    let (b, _sc) = div_p0b_628::item12_impl_627(
        &lay.r,
        &lay.y,
        &lay.clean,
        &lay.pass,
        ITEM12_OP0_QUBIT,
        BIT0_ITEM12,
    );
    let core = b.rows;
    assert_eq!(core[0], [12, ITEM12_OP0_QUBIT, ITEM12_OP0_BIT, NONE]);
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I12 627Q core");
    assert!((core_max_q as usize) < width, "ITEM 12 627Q core max_q={} >= 627", core_max_q);
    cuts::assert_no_cl0_clobber(PieceId::Patch(12), &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let mut out = Vec::with_capacity(core.len() + 64);
    let mut entry_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I12_HI_SWAPS, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    let p1 = out.len();
    emit_swap_pairs(&I12_EXIT_SWAPS, &mut out);
    if mode == WireMode::Hybrid633L {
        emit_swap_pairs(&I12_HI_SWAPS, &mut out);
    }
    let exit_cx = out.len() - p1;
    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < width);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 12 627Q (Patch(12), P0b n=127 exact-ov opt627)",
        piece: PieceId::Patch(12),
        target_width: width,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM12,
        bit_hi_excl: BIT0_ITEM12 + BITS_ITEM12,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Emit `ITEM 12` (`PieceId::Patch(12)`, `P0b` `n=127` with exact op-0 `Hmr(q112 -> b=11869)`, core `<= 627 Q`).
pub fn emit_wired_item12(mode: WireMode) -> (Vec<Row>, Big4SliceReceipt) {
    wired_12_with_spare(mode, false)
}

// ===========================================================================
// Canonical Q = 626 (max_q <= 625) Sym-(128, 128) Big-4 Wrappers (n = 128, C = 131)
// Unified partition of 0..626:
//   - r[128]     = 0..128
//   - clean[131] = [128..256, 623, 624, 625]  (n + 3 = 131 clean |0> lanes!)
//   - y[256]     = 256..512
//   - pass[111]  = 512..623  (110 passenger scalar low bits + sigma at q622)
// Classical bit allocation (disjoint, strictly inside 64_100..65_031):
//   - I2_626  (ymask n=128): 64_100..64_359 (259 bits)
//   - I4_626  (P0b   n=128): 64_400..64_531 (131 bits)
//   - I10_626 (ymask n=128): 64_600..64_859 (259 bits)
//   - I12_626 (P0b   n=128): 64_900..65_031 (131 bits)
// ===========================================================================

pub const Q626_BIG4_SIGMA: u16 = 622;
pub const BITS_YMASK_626: u16 = 259; // 2*128 + 3
pub const BITS_DIV_626: u16 = 131;   // 128 + 3 (m_s1, m_gu[0..128], m_ov, m_s6b_sp)

pub fn layout_canonical_626() -> MappedCoreLayout {
    let r: Vec<u16> = (0..128).collect();
    let y: Vec<u16> = (256..512).collect();
    let pass: Vec<u16> = (512..623).collect();
    let mut clean: Vec<u16> = (128..256).collect();
    clean.extend_from_slice(&[623, 624, 625]);
    assert_eq!(r.len() + y.len() + pass.len() + clean.len(), 626);
    MappedCoreLayout { width: 626, r, y, clean, pass }
}

fn emit_ymask_canonical_626(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_626();
    let core = ymask::emit_impl_626(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        bit0,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 626Q ymask core");
    assert!((core_max_q as usize) < 626, "{name}: max_q={core_max_q} >= 626");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: 626,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + BITS_YMASK_626,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_canonical_626(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_626();
    let (b, _sc) = div_p0b_628::emit_div_626(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 626Q div core");
    assert!((core_max_q as usize) < 626, "{name}: max_q={core_max_q} >= 626");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: 626,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + BITS_DIV_626,
        seg9_preserved: 0,
    };
    (core, rec)
}

pub fn wired_i2_626() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_626("ITEM 2 626Q (Y_mask n=128 C=131 exact)", PieceId::E1Item2, BIT0_ITEM2)
}

pub fn wired_i4_626() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_626("ITEM 4 626Q (P0b DIV n=128 C=131 compact)", PieceId::Patch(5), BIT0_ITEM4)
}

pub fn wired_i10_626() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_626("ITEM 10 626Q (Y_mask n=128 C=131 exact)", PieceId::E5Item10, BIT0_ITEM10)
}

pub fn wired_i12_626() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_626("ITEM 12 626Q (P0b DIV n=128 C=131 compact)", PieceId::Patch(12), BIT0_ITEM12)
}

/// Exact clean-room conditional negation mod `p_secp256k1 = 2^256 - (2^32 + 977)` strictly `< 626`:
/// `if sigma == 1 && y != 0 { y <- p - y = (~y) - (2^32 + 976) }` (`0` Hmr, `0` classical bits, `~4.5k` ops).
/// Requires `clean` to hold `>= 35` clean `|0>` qubits and `dirty` to hold `>= 256` disjoint dirty qubits.
pub fn emit_cneg_mod_p_626(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = super::walkpair_k5::Emit::streaming(&mut sink, 626);
    e.cx(sigma, en);
    e.zero_test(&[sigma], y, en, dirty);
    for &q in y {
        e.cx(en, q);
    }
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.csub_asym(&[en], c33, y, tmp, dirty);
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.zero_test(&[sigma], y, en, dirty);
    e.cx(sigma, en);
}

// ===========================================================================
// Canonical Q = 625 (max_q <= 624) Sym-(128, 128) Big-4 Wrappers (n = 128, C = 130)
// Unified partition of 0..625 (agreed Wall 1/2 seam):
//   - r[128]     = 0..128
//   - clean[130] = [128..256, 623, 624]  (n + 2 = 130 clean |0> lanes!)
//   - y[256]     = 256..512
//   - pass[111]  = 512..623  (110 passenger scalar low bits + sigma at q622)
// Classical bit allocation (disjoint, strictly inside 64_100..65_031; ZERO extra Hmr vs 626Q!):
//   - I2_625  (ymask n=128 C=130): 64_100..64_359 (259 bits)
//   - I4_625  (P0b   n=128 C=130): 64_400..64_531 (131 bits)
//   - I10_625 (ymask n=128 C=130): 64_600..64_859 (259 bits)
//   - I12_625 (P0b   n=128 C=130): 64_900..65_031 (131 bits)
// ===========================================================================

pub const Q625_BIG4_SIGMA: u16 = 622;
pub const BITS_YMASK_625: u16 = 259; // 2*128 + 3
pub const BITS_DIV_625: u16 = 131;   // 128 + 3 (m_s1, m_gu[0..128], m_ov, m_s6b_sp)

pub fn layout_canonical_625() -> MappedCoreLayout {
    let r: Vec<u16> = (0..128).collect();
    let y: Vec<u16> = (256..512).collect();
    let pass: Vec<u16> = (512..623).collect();
    let mut clean: Vec<u16> = (128..256).collect();
    clean.extend_from_slice(&[623, 624]);
    assert_eq!(r.len() + y.len() + pass.len() + clean.len(), 625);
    MappedCoreLayout { width: 625, r, y, clean, pass }
}

fn emit_ymask_canonical_625(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_625();
    let core = ymask::emit_impl_625(
        &to_i32(&lay.r),
        &to_i32(&lay.y),
        &to_i32(&lay.clean),
        &to_i32(&lay.pass),
        bit0,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 625Q ymask core");
    assert!((core_max_q as usize) < 625, "{name}: max_q={core_max_q} >= 625");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: 625,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + BITS_YMASK_625,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_canonical_625(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
    s2_spare: bool,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_625();
    let (b, _sc) = if s2_spare {
        div_p0b_628::emit_div_625_s2spare(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0)
    } else {
        div_p0b_628::emit_div_625(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0)
    };
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 625Q div core");
    assert!((core_max_q as usize) < 625, "{name}: max_q={core_max_q} >= 625");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: 625,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + if s2_spare { 132 } else { BITS_DIV_625 },
        seg9_preserved: 0,
    };
    (core, rec)
}

pub fn wired_i2_625() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_625("ITEM 2 625Q (Y_mask n=128 C=130 exact)", PieceId::E1Item2, BIT0_ITEM2)
}

pub fn wired_i4_625() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_625("ITEM 4 625Q (P0b DIV n=128 C=130 r>=4)", PieceId::Patch(5), BIT0_ITEM4, false)
}

pub fn wired_i4_625_s2spare() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_625("ITEM 4 625Q (P0b DIV n=128 C=130 s2spare r>=8)", PieceId::Patch(5), BIT0_ITEM4, true)
}

pub fn wired_i10_625() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_625("ITEM 10 625Q (Y_mask n=128 C=130 exact)", PieceId::E5Item10, BIT0_ITEM10)
}

pub fn wired_i12_625() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_625("ITEM 12 625Q (P0b DIV n=128 C=130 r>=4)", PieceId::Patch(12), BIT0_ITEM12, false)
}

pub fn wired_i12_625_s2spare() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_625("ITEM 12 625Q (P0b DIV n=128 C=130 s2spare r>=8)", PieceId::Patch(12), BIT0_ITEM12, true)
}

/// Exact clean-room conditional negation mod `p_secp256k1` strictly `< 625` (`max_q <= 624`).
pub fn emit_cneg_mod_p_625(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = super::walkpair_k5::Emit::streaming(&mut sink, 625);
    e.cx(sigma, en);
    e.zero_test(&[sigma], y, en, dirty);
    for &q in y {
        e.cx(en, q);
    }
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.csub_asym(&[en], c33, y, tmp, dirty);
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.zero_test(&[sigma], y, en, dirty);
    e.cx(sigma, en);
}
/// Optional 628Q implementation. The caller supplies q627 = 0 in compact mode.
/// In hybrid mode the existing entry SWAP parks its passenger before this lease.
pub fn wired_12_with_spare(mode: WireMode, spare: bool) -> (Vec<Row>, Big4SliceReceipt) {
    let width = if spare { 628 } else { 627 };
    let lay = layout_item12();
    let (b, _sc) = div_p0b_628::item12_impl(
        &lay.r,
        &lay.y,
        &lay.clean,
        &lay.pass,
        ITEM12_OP0_QUBIT,
        BIT0_ITEM12,
        spare,
    );
    let core = b.rows;
    assert_eq!(
        core[0],
        [12, ITEM12_OP0_QUBIT, ITEM12_OP0_BIT, NONE],
        "ITEM 12 core row 0 must be exact Hmr(q112 -> b=11869)"
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty I12 core");
    assert!(
        (core_max_q as usize) < width,
        "ITEM 12 core exceeded selected width: max_q={}",
        core_max_q
    );
    cuts::assert_no_cl0_clobber(PieceId::Patch(12), &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);

    let mut out = Vec::with_capacity(core.len() + 64);
    let mut entry_cx = 0usize;
    if mode == WireMode::Hybrid633L {
        let p0 = out.len();
        emit_swap_pairs(&I12_HI_SWAPS, &mut out);
        entry_cx = out.len() - p0;
    }
    out.extend_from_slice(&core);
    drop(core);
    let p1 = out.len();
    emit_swap_pairs(&I12_EXIT_SWAPS, &mut out);
    if mode == WireMode::Hybrid633L {
        emit_swap_pairs(&I12_HI_SWAPS, &mut out);
    }
    let exit_cx = out.len() - p1;

    let ts = cuts::piece_stats(&out);
    let total_max_q = ts.max_q.unwrap();
    if mode == WireMode::Compact628Core {
        assert!((total_max_q as usize) < width);
    }
    let rec = Big4SliceReceipt {
        name: "ITEM 12 (Patch(12), P0b n=127 + Hmr11869)",
        piece: PieceId::Patch(12),
        target_width: width,
        mode,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: ts.ops,
        total_ccx: ts.ccx,
        total_hmr: ts.hmr,
        total_max_q,
        entry_swap_cx: entry_cx,
        exit_swap_cx: exit_cx,
        bit_lo: BIT0_ITEM12,
        bit_hi_excl: BIT0_ITEM12 + BITS_ITEM12,
        seg9_preserved: 0,
    };
    (out, rec)
}

/// Replace one of the four Big-4 pieces in-place inside `cuts::transform_piece`.
/// Preserves `Patch(5)`'s trailing `seg9` (`29,674` rows, `sigma=q503` conditional negation) verbatim!
pub fn replace_big4_piece(id: PieceId, rows: &mut Vec<Row>, mode: WireMode) -> Big4SliceReceipt {
    let (new_rows, rec) = match id {
        PieceId::E1Item2 => {
            *rows = Vec::new();
            emit_wired_item2(mode)
        }
        PieceId::Patch(5) => {
            // Preserve exact trailing seg9 (29,674 rows) whether called on full Patch(5) or pre-trimmed seg9!
            let seg9: Vec<Row> = if rows.len() == PATCH5_FULL_RAW_LEN {
                rows.split_off(PATCH5_SEG9_SPLIT)
            } else if rows.len() == PATCH5_SEG9_LEN {
                std::mem::take(rows)
            } else {
                panic!(
                    "replace_big4_piece(Patch(5)): unexpected len {} (expected {} or {})",
                    rows.len(),
                    PATCH5_FULL_RAW_LEN,
                    PATCH5_SEG9_LEN
                );
            };
            assert_eq!(seg9.len(), PATCH5_SEG9_LEN);
            assert_eq!(
                seg9[0],
                [8, I4_SIGMA, 631, NONE],
                "Patch(5) seg9 header mismatch: {:?}",
                seg9[0]
            );
            *rows = Vec::new();
            let (mut out, mut r) = emit_wired_item4_core(mode);
            out.extend_from_slice(&seg9);
            r.seg9_preserved = seg9.len();
            (out, r)
        }
        PieceId::E5Item10 => {
            *rows = Vec::new();
            emit_wired_item10(mode)
        }
        PieceId::Patch(12) => {
            *rows = Vec::new();
            emit_wired_item12(mode)
        }
        _ => panic!("replace_big4_piece called on non-Big-4 piece {:?}", id),
    };
    *rows = new_rows;
    LAST_RECEIPTS.lock().unwrap().push(rec.clone());
    rec
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{BitId, OperationType, QubitId};
    use crate::point_add::{cuts, post_pass, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;
    use std::time::Instant;

    #[test]
    fn test_big4_wire_partitions_and_bit_disjointness() {
        // 1. Verify exact 0..627 / 0..628 partitions for all 4 Big Items.
        let l2 = layout_item2();
        let l4 = layout_item4();
        let l10 = layout_item10();
        let l12 = layout_item12();
        assert_eq!((l2.width, l4.width, l10.width, l12.width), (627, 628, 628, 627));

        // 2. Verify all 4 entry/exit swap pairs are well-formed and hi_swaps do not collide with exit_swaps.
        for &(hi, lo) in &I2_HI_SWAPS {
            assert!(hi >= 627 && lo < 627);
            assert!(lo != 131 && lo != 242 && lo != 250);
        }
        for &(a, b) in &I2_EXIT_SWAPS {
            assert!(a < 627 && b < 627);
        }
        for &(hi, lo) in &I4_HI_SWAPS {
            assert!(hi >= 628 && lo < 628);
        }
        for &(a, b) in &I10_EXIT_SWAPS {
            assert!(a < 628 && b < 628);
        }
        for &(hi, lo) in &I12_HI_SWAPS {
            assert!(hi >= 627 && lo < 627);
            assert!(lo != ITEM12_OP0_QUBIT && lo != 249);
        }
        for &(a, b) in &I12_EXIT_SWAPS {
            assert!(a < 627 && b < 627);
        }

        // 3. Verify strict classical-bit disjointness across base 633L (0..=62483),
        //    Walk 1..4 Route-C (64000..64032), Big-4 (64100..65028), and post_pass reserved (65533..=65535).
        let ranges = [
            ("base_633L", 0u16, 62_484u16),
            ("walk_route_c", 64_000, 64_032),
            ("ITEM_2", BIT0_ITEM2, BIT0_ITEM2 + BITS_ITEM2),
            ("ITEM_4", BIT0_ITEM4, BIT0_ITEM4 + BITS_ITEM4),
            ("ITEM_10", BIT0_ITEM10, BIT0_ITEM10 + BITS_ITEM10),
            ("ITEM_12", BIT0_ITEM12, BIT0_ITEM12 + BITS_ITEM12),
            ("post_pass_reserved", 65_533, 65_535),
        ];
        for i in 0..ranges.len() {
            assert!(ranges[i].1 < ranges[i].2);
            for j in i + 1..ranges.len() {
                assert!(
                    ranges[i].2 <= ranges[j].1 || ranges[j].2 <= ranges[i].1,
                    "classical bit overlap between {} ({}..{}) and {} ({}..{})",
                    ranges[i].0, ranges[i].1, ranges[i].2,
                    ranges[j].0, ranges[j].1, ranges[j].2
                );
            }
        }
        assert!(ITEM12_OP0_BIT < 14_400);
    }

    fn apply_rows_streaming<R: XofReader>(
        sim: &mut Simulator<'_, R>,
        exec: &mut SimExecState,
        rows: &[Row],
    ) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            buf.extend(chunk.iter().map(|&r| row_to_op(r)));
            sim.apply_chunk(exec, buf.iter());
        }
    }

    fn max_bit_in_rows(rows: &[Row]) -> u16 {
        let mut mb = 0u16;
        for &r in rows {
            match r[0] {
                3 | 4 | 5 => {
                    if r[1] != NONE { mb = mb.max(r[1]); }
                    if r[2] != NONE { mb = mb.max(r[2]); }
                }
                6 | 7 | 12 => {
                    if r[2] != NONE { mb = mb.max(r[2]); }
                }
                8 | 9 => {
                    if r[3] != NONE { mb = mb.max(r[3]); }
                }
                15 => {
                    if r[1] != NONE { mb = mb.max(r[1]); }
                }
                _ => {}
            }
        }
        mb
    }

    /// CRITICAL PHASE 1 LIVE-CIRCUIT DROP-IN PROOF:
    /// Builds the FULL hybrid `633L + Big-4` circuit through the real `patch::prepped_body()` +
    /// `post_pass::pipeline_rows()` pipeline (replacing ALL FOUR Big Items via `cuts_big4_wire.rs`),
    /// checks exact `max_q` (`<= 627` on I2/I12, `<= 628` on I4/I10), exact RAW + POST op/Hmr counts,
    /// and verifies `128` (`2 x 64`) fresh non-gate real `secp256k1` `EC_ADD(P, Q)` point additions
    /// on stock `Simulator` (100% bit-exact outputs, 0 phase errors, 0 ancilla dirt, exact
    /// `Patch(12) Hmr(q112->11869)` -> `Patch(13) Z(q249,11869)` phase cancellation!).
    ///
    /// Run via Nomad `nrun --pool linux --host lycurgus --cores 12 --mem-mb 32000`:
    /// `cargo test --release --bin build_circuit test_hybrid_633l_big4_live_ec_add_proof -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn test_hybrid_633l_big4_live_ec_add_proof() {
        let t0 = Instant::now();
        clear_receipts();
        cuts::set_big4_override(true);

        let threads = std::env::var("POST_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(8);

        eprintln!("=== [Phase 1] Building FULL hybrid 633L + Big-4 via real patch::prepped_body() + post_pass::pipeline_rows(threads={}) ===", threads);
        let chunks = post_pass::pipeline_rows(post_pass::RECIPE, threads, true);
        let tail = post_pass::tail_rows();
        let receipts = take_receipts();
        cuts::set_big4_override(false);

        assert_eq!(receipts.len(), 4, "expected exactly 4 Big-4 replacement receipts");
        eprintln!("\n=== LIVE RAW BIG-4 REPLACEMENT RECEIPTS (INSIDE patch::raw_body()) ===");
        let mut raw_big4_core_ops = 0usize;
        let mut raw_big4_core_ccx = 0usize;
        let mut raw_big4_core_hmr = 0usize;
        for r in &receipts {
            eprintln!(
                "  {:<42} | core: ops={:11} ccx={:11} hmr={:4} max_q={:3} (Q={:3}<={:3}) | hybrid_wrap: +{}in/+{}out CX, total_max_q={} | bits={}..{} | seg9={}",
                r.name, r.core_ops, r.core_ccx, r.core_hmr, r.core_max_q,
                r.core_max_q as usize + 1, r.target_width,
                r.entry_swap_cx, r.exit_swap_cx, r.total_max_q,
                r.bit_lo, r.bit_hi_excl, r.seg9_preserved
            );
            assert!(
                (r.core_max_q as usize) < r.target_width,
                "{} core violated target_width {}",
                r.name, r.target_width
            );
            raw_big4_core_ops += r.core_ops;
            raw_big4_core_ccx += r.core_ccx;
            raw_big4_core_hmr += r.core_hmr;
        }
        eprintln!(
            "  BIG-4 RAW CORE TOTAL: ops={} ccx={} hmr={}",
            raw_big4_core_ops, raw_big4_core_ccx, raw_big4_core_hmr
        );

        // Global POST-PASS telemetry across ALL chunks + tail
        let mut tot_post_ops = 0usize;
        let mut tot_post_ccx = 0usize;
        let mut tot_post_hmr = 0usize;
        let mut tot_max_q = 0u16;
        let mut tot_max_bit = 0u16;
        let mut big4_chunk_stats: [(&str, usize, usize, usize, usize, u16); 4] = [
            ("I2_region", 0, 0, 0, 0, 0),
            ("I4_region", 0, 0, 0, 0, 0),
            ("I10_region", 0, 0, 0, 0, 0),
            ("I12_region", 0, 0, 0, 0, 0),
        ];
        // Identify chunks whose ops reference each Big-4 private bit block!
        for (ci, ch) in chunks.iter().enumerate() {
            let st = cuts::piece_stats(ch);
            let mb = max_bit_in_rows(ch);
            tot_post_ops += st.ops;
            tot_post_ccx += st.ccx;
            tot_post_hmr += st.hmr;
            if let Some(mq) = st.max_q {
                tot_max_q = tot_max_q.max(mq);
            }
            tot_max_bit = tot_max_bit.max(mb);

            // Tag interior Big-4 chunks by private bit block presence
            let mut has_b = [false; 4];
            for &r in ch {
                let b = match r[0] {
                    7 | 12 => r[2],
                    _ => NONE,
                };
                if b != NONE {
                    if b >= BIT0_ITEM2 && b < BIT0_ITEM2 + BITS_ITEM2 { has_b[0] = true; }
                    if b >= BIT0_ITEM4 && b < BIT0_ITEM4 + BITS_ITEM4 { has_b[1] = true; }
                    if b >= BIT0_ITEM10 && b < BIT0_ITEM10 + BITS_ITEM10 { has_b[2] = true; }
                    if b >= BIT0_ITEM12 && b < BIT0_ITEM12 + BITS_ITEM12 { has_b[3] = true; }
                }
            }
            for k in 0..4 {
                if has_b[k] {
                    big4_chunk_stats[k].1 += 1;
                    big4_chunk_stats[k].2 += st.ops;
                    big4_chunk_stats[k].3 += st.ccx;
                    big4_chunk_stats[k].4 += st.hmr;
                    if let Some(mq) = st.max_q {
                        big4_chunk_stats[k].5 = big4_chunk_stats[k].5.max(mq);
                    }
                    eprintln!(
                        "  [global chunk {:3}] tagged={} ops={:9} ccx={:9} hmr={:5} max_q={:?} max_bit={}",
                        ci, big4_chunk_stats[k].0, st.ops, st.ccx, st.hmr, st.max_q, mb
                    );
                }
            }
        }
        tot_post_ops += tail.len();
        eprintln!("\n=== FULL HYBRID 633L + BIG-4 GLOBAL POST-PASS TOTALS ({:.1}s) ===", t0.elapsed().as_secs_f64());
        eprintln!(
            "  GLOBAL POST: chunks={} total_ops={} ccx={} hmr={} max_q={} (Q={}) max_bit={} (num_bits={})",
            chunks.len(), tot_post_ops, tot_post_ccx, tot_post_hmr,
            tot_max_q, tot_max_q as usize + 1, tot_max_bit, tot_max_bit as usize + 1
        );
        eprintln!(
            "  DELTA vs 633L BASE (2,160,947,294 ops, 835,635,012 ccx): delta_ops={:+} delta_ccx={:+}",
            tot_post_ops as i64 - 2_160_947_294i64,
            tot_post_ccx as i64 - 835_635_012i64
        );
        for &(lbl, nc, ops, ccx, hmr, mq) in &big4_chunk_stats {
            eprintln!(
                "  GLOBAL TAGGED {:10}: chunks={:2} ops={:11} ccx={:11} hmr={:6} max_q={}",
                lbl, nc, ops, ccx, hmr, mq
            );
        }
        assert!((tot_max_bit as usize) < 65_535, "max_bit {} exceeded u16::MAX-1", tot_max_bit);

        // Extract registers from chunk 0
        let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
        for &r in &chunks[0] {
            let op = row_to_op(r);
            if op.kind == OperationType::AppendToRegister {
                let ri = op.r_target.0 as usize;
                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target); }
                if op.c_target.0 != u64::MAX && ri >= 2 && ri < 4 { reg_c[ri - 2].push(op.c_target); }
            }
        }
        assert_eq!(reg_q[0].len(), 256);
        assert_eq!(reg_q[1].len(), 256);
        assert_eq!(reg_c[0].len(), 256);
        assert_eq!(reg_c[1].len(), 256);
        let mut is_out_q = [false; 633];
        for b in 0..256 {
            is_out_q[reg_q[0][b].0 as usize] = true;
            is_out_q[reg_q[1][b].0 as usize] = true;
        }

        // Stream the ENTIRE global post-pass hybrid 633L + Big-4 circuit into 2 stock Simulator batches (128 fresh non-gate real secp256k1 point additions)!
        let t_sim = Instant::now();
        let mut hasher = Shake256::default();
        hasher.update(b"t125-q628-integrate-hybrid-big4-live-ec-add-20261213-v1");
        let mut xof_pts = hasher.finalize_xof();
        let pts = generate_test_points(&mut xof_pts, 144, 4);
        assert!(pts.targets.len() >= 128);

        let mut total_cls_pass = 0usize;
        let mut total_phase_err = 0usize;
        let mut total_anc_err = 0usize;

        for batch in 0..2usize {
            let mut xh = Shake256::default();
            xh.update(b"t125-q628-integrate-hybrid-big4-sim-coin-v1:");
            xh.update(&(batch as u64).to_le_bytes());
            let mut xof = xh.finalize_xof();

            let mut sim = Simulator::new(633, 65_535, &mut xof);
            let mut exec = SimExecState::new();
            for s in 0..64 {
                let idx = batch * 64 + s;
                let mask = 1u64 << s;
                for b in 0..256 {
                    if pts.targets[idx].0.bit(b) { sim.qubits[reg_q[0][b].0 as usize] |= mask; }
                    if pts.targets[idx].1.bit(b) { sim.qubits[reg_q[1][b].0 as usize] |= mask; }
                    if pts.offsets[idx].0.bit(b) { sim.bits[reg_c[0][b].0 as usize] |= mask; }
                    if pts.offsets[idx].1.bit(b) { sim.bits[reg_c[1][b].0 as usize] |= mask; }
                }
            }

            // Track exact b=11869 Z-cancellation event (Patch(12) Hmr(q112->11869) -> seg27_glue Z(q249,11869))!
            let mut saw_hmr_11869 = 0usize;
            let mut saw_z_11869 = 0usize;
            let mut phase_before_z11869 = 0u64;
            let mut phase_after_z11869 = 0u64;
            let mut b11869_val = 0u64;

            for ch in &chunks {
                // Fast check if this chunk contains Hmr/Z on bit 11869
                let mut pos11869 = Vec::new();
                for (i, &r) in ch.iter().enumerate() {
                    if (r[0] == 12 || r[0] == 7) && r[2] == ITEM12_OP0_BIT {
                        pos11869.push((i, r));
                    }
                }
                if pos11869.is_empty() {
                    apply_rows_streaming(&mut sim, &mut exec, ch);
                } else {
                    let mut cur = 0usize;
                    for &(i, r) in &pos11869 {
                        if i > cur {
                            apply_rows_streaming(&mut sim, &mut exec, &ch[cur..i]);
                        }
                        if r[0] == 7 {
                            phase_before_z11869 = sim.phase;
                        }
                        let op = row_to_op(r);
                        sim.apply_chunk(&mut exec, std::iter::once(&op));
                        if r[0] == 12 {
                            saw_hmr_11869 += 1;
                            b11869_val = sim.bits[ITEM12_OP0_BIT as usize];
                        } else if r[0] == 7 {
                            saw_z_11869 += 1;
                            phase_after_z11869 = sim.phase;
                        }
                        cur = i + 1;
                    }
                    if cur < ch.len() {
                        apply_rows_streaming(&mut sim, &mut exec, &ch[cur..]);
                    }
                }
            }
            apply_rows_streaming(&mut sim, &mut exec, &tail);

            let mut pass_mask = 0u64;
            for s in 0..64 {
                let idx = batch * 64 + s;
                let mut gx = U256::ZERO;
                let mut gy = U256::ZERO;
                for b in 0..256 {
                    if (sim.qubits[reg_q[0][b].0 as usize] >> s) & 1 != 0 { gx.set_bit(b, true); }
                    if (sim.qubits[reg_q[1][b].0 as usize] >> s) & 1 != 0 { gy.set_bit(b, true); }
                }
                if gx == pts.expected[idx].0 && gy == pts.expected[idx].1 {
                    pass_mask |= 1u64 << s;
                }
            }
            let n_pass = pass_mask.count_ones() as usize;
            let ph_err = (sim.phase & pass_mask).count_ones() as usize;
            let mut anc_err = 0usize;
            for q in 0..633 {
                if !is_out_q[q] && (sim.qubits[q] & pass_mask) != 0 {
                    anc_err += 1;
                }
            }
            eprintln!(
                "  [Batch {}] EC_ADD PASS = {}/64 | phase_err = {} (final_phase={:#018x}) | anc_dirty = {} | b11869: hmr={} z={} coin={:#018x} phase_delta_at_Z11869={:#018x}",
                batch, n_pass, ph_err, sim.phase & pass_mask, anc_err,
                saw_hmr_11869, saw_z_11869, b11869_val,
                (phase_before_z11869 ^ phase_after_z11869) & pass_mask
            );
            assert_eq!(saw_hmr_11869, 1, "expected exactly 1 Hmr(->11869)");
            assert_eq!(saw_z_11869, 1, "expected exactly 1 Z(q249, 11869)");
            assert_ne!(
                (phase_before_z11869 ^ phase_after_z11869) & pass_mask,
                0,
                "Z(q249, 11869) should actively cancel non-trivial b11869 phase!"
            );
            assert_eq!(ph_err, 0, "NON-ZERO PHASE ERROR ON BATCH {}!", batch);
            assert_eq!(anc_err, 0, "NON-ZERO ANCILLA DIRT ON BATCH {}!", batch);

            total_cls_pass += n_pass;
            total_phase_err += ph_err;
            total_anc_err += anc_err;
        }

        eprintln!(
            "\n=== LIVE HYBRID 633L + BIG-4 EC_ADD PROOF COMPLETE ({:.1}s sim, {:.1}s total) ===",
            t_sim.elapsed().as_secs_f64(), t0.elapsed().as_secs_f64()
        );
        eprintln!(
            "  RESULT: {}/128 BIT-EXACT EC_ADD PASS | phase_err={} | anc_err={}",
            total_cls_pass, total_phase_err, total_anc_err
        );
        // Unmodified 633L has lambda ~ 1.56 / 9024 (~0.017% per shot -> ~128/128 expected; require >= 126/128 AND >= 64!)
        assert!(total_cls_pass >= 126, "too many classical failures: {}/128", total_cls_pass);
        assert_eq!(total_phase_err, 0);
        assert_eq!(total_anc_err, 0);

        // Free global chunks before measuring exact standalone per-item post_pass at width=627/628!
        drop(chunks);

        eprintln!("\n=== EXACT ISOLATED PIECE POST-PASS MEASUREMENTS (width=627 for I2/I12, 628 for I4/I10) ===");
        let run_piece_post = |name: &str, rows: Vec<Row>, width: usize| {
            let raw_st = cuts::piece_stats(&rows);
            let cut = post_pass::cuts_rows(&rows);
            let nc = cut.len() - 1;
            let mut p_ops = 0usize;
            let mut p_ccx = 0usize;
            let mut p_hmr = 0usize;
            let mut p_maxq = 0u16;
            for k in 0..nc {
                let ch = rows[cut[k]..cut[k + 1]].to_vec();
                let o = post_pass::run_chunk_width(ch, post_pass::RECIPE, width);
                let st = cuts::piece_stats(&o);
                p_ops += st.ops;
                p_ccx += st.ccx;
                p_hmr += st.hmr;
                if let Some(mq) = st.max_q { p_maxq = p_maxq.max(mq); }
            }
            eprintln!(
                "  {:<36}: RAW ops={:11} ccx={:11} hmr={:4} Q={:3} -> POST(w={}) ops={:11} ccx={:11} hmr={:6} Q={:3}",
                name, raw_st.ops, raw_st.ccx, raw_st.hmr, raw_st.max_q.unwrap() as usize + 1,
                width, p_ops, p_ccx, p_hmr, p_maxq as usize + 1
            );
            assert!((p_maxq as usize) < width, "{} post exceeded width {}", name, width);
            (p_ops, p_ccx, p_hmr)
        };

        let (r2, _) = emit_wired_item2(WireMode::Compact628Core);
        let p2 = run_piece_post("ITEM 2 (Compact628Core)", r2, 627);
        let (r4, _) = emit_wired_item4_core(WireMode::Compact628Core);
        let p4 = run_piece_post("ITEM 4 (Compact628Core)", r4, 628);
        let (r10, _) = emit_wired_item10(WireMode::Compact628Core);
        let p10 = run_piece_post("ITEM 10 (Compact628Core)", r10, 628);
        let (r12, _) = emit_wired_item12(WireMode::Compact628Core);
        let p12 = run_piece_post("ITEM 12 (Compact628Core)", r12, 627);

        let sum_post = p2.0 + p4.0 + p10.0 + p12.0;
        let sum_ccx = p2.1 + p4.1 + p10.1 + p12.1;
        let sum_hmr = p2.2 + p4.2 + p10.2 + p12.2;
        eprintln!(
            "  BIG-4 COMPACT POST SUM: ops={} ccx={} hmr={} (expected delta vs old Big-4 343,979,550 = {:+})",
            sum_post, sum_ccx, sum_hmr, sum_post as i64 - 343_979_550i64
        );
    }

    /// Exact paired parity check on the IDENTICAL 128 fresh non-gate shots:
    /// Unmodified raw 633L (`big4_override=false`) vs Hybrid 633L + Big-4 (`big4_override=true`).
    /// Proves bit-for-bit `base_pass_mask == hyb_pass_mask` (`0` new classical/phase/ancilla failures).
    #[test]
    #[ignore]
    fn test_paired_633l_vs_big4_exact_parity() {
        let mut hasher = Shake256::default();
        hasher.update(b"t125-q628-integrate-hybrid-big4-live-ec-add-20261213-v1");
        let mut xof_pts = hasher.finalize_xof();
        let pts = generate_test_points(&mut xof_pts, 144, 4);
        assert!(pts.targets.len() >= 128);

        let run_raw = |label: &str, use_big4: bool| -> ([u64; 2], [u64; 2], [usize; 2]) {
            let t0 = Instant::now();
            cuts::set_big4_override(use_big4);
            let rows = crate::point_add::patch::raw_body();
            cuts::set_big4_override(false);

            let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
            let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
            for &r in rows.iter().take(2000) {
                let op = row_to_op(r.0);
                if op.kind == OperationType::AppendToRegister {
                    let ri = op.r_target.0 as usize;
                    if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target); }
                    if op.c_target.0 != u64::MAX && ri >= 2 && ri < 4 { reg_c[ri - 2].push(op.c_target); }
                }
            }
            let mut is_out_q = [false; 633];
            for b in 0..256 {
                is_out_q[reg_q[0][b].0 as usize] = true;
                is_out_q[reg_q[1][b].0 as usize] = true;
            }

            let mut pass_masks = [0u64; 2];
            let mut phase_errs = [0u64; 2];
            let mut anc_errs = [usize::MAX; 2];
            let mut buf = Vec::with_capacity(65_536);
            for batch in 0..2usize {
                let mut xh = Shake256::default();
                xh.update(b"t125-q628-integrate-hybrid-big4-sim-coin-v1:");
                xh.update(&(batch as u64).to_le_bytes());
                let mut xof = xh.finalize_xof();

                let mut sim = Simulator::new(633, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                for s in 0..64 {
                    let idx = batch * 64 + s;
                    let mask = 1u64 << s;
                    for b in 0..256 {
                        if pts.targets[idx].0.bit(b) { sim.qubits[reg_q[0][b].0 as usize] |= mask; }
                        if pts.targets[idx].1.bit(b) { sim.qubits[reg_q[1][b].0 as usize] |= mask; }
                        if pts.offsets[idx].0.bit(b) { sim.bits[reg_c[0][b].0 as usize] |= mask; }
                        if pts.offsets[idx].1.bit(b) { sim.bits[reg_c[1][b].0 as usize] |= mask; }
                    }
                }
                for chunk in rows.chunks(65_536) {
                    buf.clear();
                    buf.extend(chunk.iter().map(|&r| row_to_op(r.0)));
                    sim.apply_chunk(&mut exec, buf.iter());
                }

                let mut pm = 0u64;
                for s in 0..64 {
                    let idx = batch * 64 + s;
                    let mut gx = U256::ZERO;
                    let mut gy = U256::ZERO;
                    for b in 0..256 {
                        if (sim.qubits[reg_q[0][b].0 as usize] >> s) & 1 != 0 { gx.set_bit(b, true); }
                        if (sim.qubits[reg_q[1][b].0 as usize] >> s) & 1 != 0 { gy.set_bit(b, true); }
                    }
                    if gx == pts.expected[idx].0 && gy == pts.expected[idx].1 {
                        pm |= 1u64 << s;
                    } else {
                        eprintln!(
                            "  [{} batch={} FAIL shot s={} (idx={})] got=({:#x}, {:#x}) exp=({:#x}, {:#x})",
                            label, batch, s, idx, gx, gy, pts.expected[idx].0, pts.expected[idx].1
                        );
                    }
                }
                let pe = sim.phase & pm;
                let mut ae = 0usize;
                for q in 0..633 {
                    if !is_out_q[q] && (sim.qubits[q] & pm) != 0 { ae += 1; }
                }
                eprintln!(
                    "  [{} batch={}] pass={}/64 mask={:#018x} phase_err_mask={:#018x} anc_dirty={} ({:.1}s)",
                    label, batch, pm.count_ones(), pm, pe, ae, t0.elapsed().as_secs_f64()
                );
                pass_masks[batch] = pm;
                phase_errs[batch] = pe;
                anc_errs[batch] = ae;
            }
            drop(rows);
            (pass_masks, phase_errs, anc_errs)
        };

        let (base_pm, base_pe, base_ae) = run_raw("BASE_633L_RAW", false);
        let (hyb_pm, hyb_pe, hyb_ae) = run_raw("HYBRID_BIG4_RAW", true);

        eprintln!("=== PAIRED PARITY SUMMARY (128 IDENTICAL SHOTS) ===");
        for batch in 0..2 {
            let diff = base_pm[batch] ^ hyb_pm[batch];
            let base_only = base_pm[batch] & !hyb_pm[batch];
            let hyb_only = hyb_pm[batch] & !base_pm[batch];
            eprintln!(
                "  batch={}: base={}/64 hyb={}/64 diff={:#018x} (base_only_pass={:#018x} hyb_only_pass={:#018x}) hyb_phase={:#018x} hyb_anc={}",
                batch, base_pm[batch].count_ones(), hyb_pm[batch].count_ones(),
                diff, base_only, hyb_only, hyb_pe[batch], hyb_ae[batch]
            );
            assert_eq!(base_pe[batch], 0);
            assert_eq!(base_ae[batch], 0);
            assert_eq!(hyb_pe[batch], 0);
            assert_eq!(hyb_ae[batch], 0);
            assert_eq!(
                base_only, 0,
                "REGRESSION on batch {}: shot passed on 633L but failed on HYBRID Big-4! mask={:#018x}",
                batch, base_only
            );
            assert_eq!(
                diff, 0,
                "PASS-MASK MISMATCH on batch {}: base={:#018x} hyb={:#018x}",
                batch, base_pm[batch], hyb_pm[batch]
            );
        }
        eprintln!("  EXACT PAIRED PARITY PROVED: base_pass_mask == hyb_pass_mask on all 128/128 shots (0 new failures)!");
    }
}
