module
public import JSP773.DCheckSound
import JSP773.MakeWitness

@[expose] public section

-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace JSP773.Interval.R1620
open JSP773.Comp JSP773.DCheck
def row : Rec := { k := 195, l := 3, Ln := 193, Ld := 2, op := false, Hn := 195, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -96, J := 1 }
private noncomputable def packed : List Nat × List Nat :=
  intervalWitness% "195 3 193 2 0 195 2 5 2 1 0 0 -96 1" "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 114 115 116 117 118 119 120 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 168 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 213 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 245 246 247 248 249 250 251 252 253 254 255 256 257 258 259 260 261 262 263 264 265 266 267 268 269 270 271 272 273 274 275 276 277 278 279 280 281 282 283 284 285 286 287 288 289 290 291 292 293 294 295 296 297 298 299 300 301 302 303 304 305 306 307 308 309 310 311 312 313 314 315 316 317 318 319 320 321 322 323 324 325 326 327 328 329 330 331 332 333 334 335 336 337 338 339 340 341 342 343 344 345 346 347 348 349 350 351 352 353 354 355 356 357 358 359 360 361 362 363 364 365 366 367 368 369 370 371 372 373 374 375 376 377 378 379 380 381 382 383 384 385 386 387 388 389 390 391 392 393 394 395 396 397 398 399 400 401 402 403 404 405 406 407 408 409 410 411 412 413 414 415 416 417 418 419 420 421 422 423 424 425 426 427 428 429 430 431 432 433 434 435 436 437 438 439 440 441 442 443 444 445 446 447 448 449 450 451 452 453 454 455 456 457 458 459 460 461 462 463 464 465 466 467 468 469 470 471 472 473 474 475 476 477 478 479 480 481 482 483 484 485 486 487 488 489 490 491 492 493 494 495 496 497 498 499 500 501 502 503 504 505 506 507 508 509 510 511 512 513 514 515 516 517 518 519 520 521 522 523 524 525 526 527 528 529 530 531 532 533 534 535 536 537 538 539 540 541 542 543 544 545 546 547 548 549 550 551 552 553 554 555 556 557 558 559 560 561 562 563 564 565 566 567 568 569 570 571 572 573 574 575 576 577 578 579 580 581 582 583 584 585 586 587 588 589 590 591 592 593 594 595 596 597 598 599 600 601 602 603 604 605 606 607 608 609 610 611 612 613 614 615 616 617 618 619 620 621 622 623 624 625 626 627 628 629 630 631 632 633 634 635 636 637 638 639 640 641 642 643 644 645 646 647 648 649 650 651 652 653 654 655 656 657 658 659 660 661 662 663 664 665 666 667 668 669 670 671 672 673 674 675 676 677 678 679 680 681 682 683 684 685 686 687 688 689 690 691 692 693 694 695 696 697 698 699 700 701 702 703 704 705 706 707 708 709 710 711 712 713 714 715 716 717 718 719 720 721 722 723 724 725 726 727 728 729 730 731 732 733 734 735 736 737 738 739 740 741 742 743 744 745 746 747 748 749 750 751 752 753 754 755 756 757 758 759 760 761 762 763 764 765 766 767 768 769 770 771 772 773 774 775 776 777 778 779 780 781 782 783 784 785 786 787 788 789 790 791 792 793 794 795 796 797 798 799 800 801 802 803 804 805 806 807 808 809 810 811 812 813 814 815 816 817 818 819 820 821 822 823 824 825 826 827 828 829 830 831 832 833 834 835 836 837 838 839 840 841 842 843 844 845 846 847 848 849 850 851 852 853 854 855 856 857 858 859 860 861 862 863 864 865 866 867 868 869 870 905 906 907 908 909 910 911 912 913" 46
private noncomputable def N := packed.1
private noncomputable def Q := packed.2
private theorem hd : headChk row 46 N Q = true := by decide +kernel
private theorem ql : Q.length = 880 := by decide +kernel
private theorem dl : (descs row).length = 880 := by decide +kernel
private theorem b0 : blockChk2 row 46 29 880 N Q 0 78 = true := by decide +kernel
private theorem b1 : blockChk2 row 46 29 880 N Q 78 78 = true := by decide +kernel
private theorem b2 : blockChk2 row 46 29 880 N Q 156 78 = true := by decide +kernel
private theorem b3 : blockChk2 row 46 29 880 N Q 234 78 = true := by decide +kernel
private theorem b4 : blockChk2 row 46 29 880 N Q 312 78 = true := by decide +kernel
private theorem b5 : blockChk2 row 46 29 880 N Q 390 78 = true := by decide +kernel
private theorem b6 : blockChk2 row 46 29 880 N Q 468 78 = true := by decide +kernel
private theorem b7 : blockChk2 row 46 29 880 N Q 546 78 = true := by decide +kernel
private theorem b8 : blockChk2 row 46 29 880 N Q 624 78 = true := by decide +kernel
private theorem b9 : blockChk2 row 46 29 880 N Q 702 78 = true := by decide +kernel
private theorem b10 : blockChk2 row 46 29 880 N Q 780 78 = true := by decide +kernel
private theorem b11 : blockChk2 row 46 29 880 N Q 858 22 = true := by decide +kernel
theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨46, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < 880, rowChk row 46 29 880 N Q i = true
  have c0 : ∀ i < 0, rowChk row 46 29 880 N Q i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 78) (hi := 78) rfl c0
    (blockChk2_rows (by rw [dl]; try omega) b0)
  have c2 := cover_step' (lo := 78) (n := 78) (hi := 156) rfl c1
    (blockChk2_rows (by rw [dl]; try omega) b1)
  have c3 := cover_step' (lo := 156) (n := 78) (hi := 234) rfl c2
    (blockChk2_rows (by rw [dl]; try omega) b2)
  have c4 := cover_step' (lo := 234) (n := 78) (hi := 312) rfl c3
    (blockChk2_rows (by rw [dl]; try omega) b3)
  have c5 := cover_step' (lo := 312) (n := 78) (hi := 390) rfl c4
    (blockChk2_rows (by rw [dl]; try omega) b4)
  have c6 := cover_step' (lo := 390) (n := 78) (hi := 468) rfl c5
    (blockChk2_rows (by rw [dl]; try omega) b5)
  have c7 := cover_step' (lo := 468) (n := 78) (hi := 546) rfl c6
    (blockChk2_rows (by rw [dl]; try omega) b6)
  have c8 := cover_step' (lo := 546) (n := 78) (hi := 624) rfl c7
    (blockChk2_rows (by rw [dl]; try omega) b7)
  have c9 := cover_step' (lo := 624) (n := 78) (hi := 702) rfl c8
    (blockChk2_rows (by rw [dl]; try omega) b8)
  have c10 := cover_step' (lo := 702) (n := 78) (hi := 780) rfl c9
    (blockChk2_rows (by rw [dl]; try omega) b9)
  have c11 := cover_step' (lo := 780) (n := 78) (hi := 858) rfl c10
    (blockChk2_rows (by rw [dl]; try omega) b10)
  have c12 := cover_step' (lo := 858) (n := 22) (hi := 880) rfl c11
    (blockChk2_rows (by rw [dl]; try omega) b11)
  exact c12
end JSP773.Interval.R1620
