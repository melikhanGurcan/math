import IntervalCertificates.JointFiniteAbsentLater

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem b7_next_960 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+960)) = true := by decide +kernel
theorem b7_next_992 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+992)) = true := by decide +kernel
theorem b7_next_1024 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+1024)) = true := by decide +kernel
theorem b7_next_1056 : atAll 32 (fun i => (checkNext b6 b7 b7f) (i+1056)) = true := by decide +kernel
theorem b7_next_1088 : atAll 24 (fun i => (checkNext b6 b7 b7f) (i+1088)) = true := by decide +kernel
theorem b7_next : atAll 1112 (checkNext b6 b7 b7f) = true := by
  refine appendCheck 1088 24 (checkNext b6 b7 b7f) ?_ b7_next_1088
  refine appendCheck 1056 32 (checkNext b6 b7 b7f) ?_ b7_next_1056
  refine appendCheck 1024 32 (checkNext b6 b7 b7f) ?_ b7_next_1024
  refine appendCheck 992 32 (checkNext b6 b7 b7f) ?_ b7_next_992
  refine appendCheck 960 32 (checkNext b6 b7 b7f) ?_ b7_next_960
  refine appendCheck 928 32 (checkNext b6 b7 b7f) ?_ b7_next_928
  refine appendCheck 896 32 (checkNext b6 b7 b7f) ?_ b7_next_896
  refine appendCheck 864 32 (checkNext b6 b7 b7f) ?_ b7_next_864
  refine appendCheck 832 32 (checkNext b6 b7 b7f) ?_ b7_next_832
  refine appendCheck 800 32 (checkNext b6 b7 b7f) ?_ b7_next_800
  refine appendCheck 768 32 (checkNext b6 b7 b7f) ?_ b7_next_768
  refine appendCheck 736 32 (checkNext b6 b7 b7f) ?_ b7_next_736
  refine appendCheck 704 32 (checkNext b6 b7 b7f) ?_ b7_next_704
  refine appendCheck 672 32 (checkNext b6 b7 b7f) ?_ b7_next_672
  refine appendCheck 640 32 (checkNext b6 b7 b7f) ?_ b7_next_640
  refine appendCheck 608 32 (checkNext b6 b7 b7f) ?_ b7_next_608
  refine appendCheck 576 32 (checkNext b6 b7 b7f) ?_ b7_next_576
  refine appendCheck 544 32 (checkNext b6 b7 b7f) ?_ b7_next_544
  refine appendCheck 512 32 (checkNext b6 b7 b7f) ?_ b7_next_512
  refine appendCheck 480 32 (checkNext b6 b7 b7f) ?_ b7_next_480
  refine appendCheck 448 32 (checkNext b6 b7 b7f) ?_ b7_next_448
  refine appendCheck 416 32 (checkNext b6 b7 b7f) ?_ b7_next_416
  refine appendCheck 384 32 (checkNext b6 b7 b7f) ?_ b7_next_384
  refine appendCheck 352 32 (checkNext b6 b7 b7f) ?_ b7_next_352
  refine appendCheck 320 32 (checkNext b6 b7 b7f) ?_ b7_next_320
  refine appendCheck 288 32 (checkNext b6 b7 b7f) ?_ b7_next_288
  refine appendCheck 256 32 (checkNext b6 b7 b7f) ?_ b7_next_256
  refine appendCheck 224 32 (checkNext b6 b7 b7f) ?_ b7_next_224
  refine appendCheck 192 32 (checkNext b6 b7 b7f) ?_ b7_next_192
  refine appendCheck 160 32 (checkNext b6 b7 b7f) ?_ b7_next_160
  refine appendCheck 128 32 (checkNext b6 b7 b7f) ?_ b7_next_128
  refine appendCheck 96 32 (checkNext b6 b7 b7f) ?_ b7_next_96
  refine appendCheck 64 32 (checkNext b6 b7 b7f) ?_ b7_next_64
  refine appendCheck 32 32 (checkNext b6 b7 b7f) ?_ b7_next_32
  exact b7_next_0

theorem b7_back_0 : atAll 128 (checkBack b6 b7 b7b) = true := by decide +kernel
theorem b7_back_128 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+128)) = true := by decide +kernel
theorem b7_back_256 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+256)) = true := by decide +kernel
theorem b7_back_384 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+384)) = true := by decide +kernel
theorem b7_back_512 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+512)) = true := by decide +kernel
theorem b7_back_640 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+640)) = true := by decide +kernel
theorem b7_back_768 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+768)) = true := by decide +kernel
theorem b7_back_896 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+896)) = true := by decide +kernel
theorem b7_back_1024 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1024)) = true := by decide +kernel
theorem b7_back_1152 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1152)) = true := by decide +kernel
theorem b7_back_1280 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1280)) = true := by decide +kernel
theorem b7_back_1408 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1408)) = true := by decide +kernel
theorem b7_back_1536 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1536)) = true := by decide +kernel
theorem b7_back_1664 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1664)) = true := by decide +kernel
theorem b7_back_1792 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1792)) = true := by decide +kernel
theorem b7_back_1920 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+1920)) = true := by decide +kernel
theorem b7_back_2048 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+2048)) = true := by decide +kernel
theorem b7_back_2176 : atAll 128 (fun i => (checkBack b6 b7 b7b) (i+2176)) = true := by decide +kernel
theorem b7_back_2304 : atAll 13 (fun i => (checkBack b6 b7 b7b) (i+2304)) = true := by decide +kernel
theorem b7_back : atAll 2317 (checkBack b6 b7 b7b) = true := by
  refine appendCheck 2304 13 (checkBack b6 b7 b7b) ?_ b7_back_2304
  refine appendCheck 2176 128 (checkBack b6 b7 b7b) ?_ b7_back_2176
  refine appendCheck 2048 128 (checkBack b6 b7 b7b) ?_ b7_back_2048
  refine appendCheck 1920 128 (checkBack b6 b7 b7b) ?_ b7_back_1920
  refine appendCheck 1792 128 (checkBack b6 b7 b7b) ?_ b7_back_1792
  refine appendCheck 1664 128 (checkBack b6 b7 b7b) ?_ b7_back_1664
  refine appendCheck 1536 128 (checkBack b6 b7 b7b) ?_ b7_back_1536
  refine appendCheck 1408 128 (checkBack b6 b7 b7b) ?_ b7_back_1408
  refine appendCheck 1280 128 (checkBack b6 b7 b7b) ?_ b7_back_1280
  refine appendCheck 1152 128 (checkBack b6 b7 b7b) ?_ b7_back_1152
  refine appendCheck 1024 128 (checkBack b6 b7 b7b) ?_ b7_back_1024
  refine appendCheck 896 128 (checkBack b6 b7 b7b) ?_ b7_back_896
  refine appendCheck 768 128 (checkBack b6 b7 b7b) ?_ b7_back_768
  refine appendCheck 640 128 (checkBack b6 b7 b7b) ?_ b7_back_640
  refine appendCheck 512 128 (checkBack b6 b7 b7b) ?_ b7_back_512
  refine appendCheck 384 128 (checkBack b6 b7 b7b) ?_ b7_back_384
  refine appendCheck 256 128 (checkBack b6 b7 b7b) ?_ b7_back_256
  refine appendCheck 128 128 (checkBack b6 b7 b7b) ?_ b7_back_128
  exact b7_back_0

theorem b7_exact : exactLayer true 7 b7 :=
  nextLayer b6_exact b7f b7b b7_next b7_back

end IntervalCertificates.Pentagons.Projection.Joint.Growth.FiniteMasks
