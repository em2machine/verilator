// DESCRIPTION: Verilator: Hierarchical parameters as generate array indices
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eric Mejdrich
// SPDX-License-Identifier: CC0-1.0

module bar #(
    int P = 0
);
  localparam int THE_LP = P;
  localparam int A = P + 1;
  localparam int CHAIN = A;
endmodule

interface bus_if;
endinterface

module child #(
    int P = 0
) (
    bus_if bus
);
  localparam int IDX = P;
endmodule

module t;
  for (genvar i = 0; i < 4; ++i) begin : foo_loop
    localparam int VALUE = i;
  end

  bar #(.P(2)) bar_inst ();
  bar other ();
  child #(.P(1)) x (.bus(later));
  wire [31:0] forward_value = foo_loop[x.IDX].VALUE;
  bus_if later ();

  initial begin
    if (foo_loop[bar_inst.THE_LP].VALUE !== 2) $stop;
    if (foo_loop[bar_inst.CHAIN].VALUE !== 3) $stop;
    if (foo_loop[other.THE_LP].VALUE !== 0) $stop;
    if (forward_value !== 1) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
