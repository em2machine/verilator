// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface bus_if;
  logic data;
endinterface

module child #(int K = 1) (bus_if port_if);
  typedef enum int {IDX = K} sel_t;
  bus_if beats[2] ();
endmodule

module t;
  // The forward connection delays specialization past generate folding.
  child #(.K(0)) x (.port_if(later));
  if ($bits(x.beats[x.IDX].data) == 1) begin : g
  end
  bus_if later ();
endmodule
