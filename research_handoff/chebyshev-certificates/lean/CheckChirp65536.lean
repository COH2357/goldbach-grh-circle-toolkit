import PackedChirp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packed_chirp_65536 : ChebyshevCertificates.Chirp.kernelProbe 16 = true := by
  decide +kernel

#print axioms packed_chirp_65536
