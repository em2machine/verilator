// DESCRIPTION: Verilator: Unresolved hierarchical parameter in a generate array index
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eric Mejdrich
// SPDX-License-Identifier: CC0-1.0

interface bus_if;
  logic data;
endinterface

module child #(
    int P = 0
) (
    bus_if bus
);
  localparam int IDX = P;
endmodule

module mid;
  child #(.P(2)) u (.bus(later));
  bus_if later ();
endmodule

module t;
  for (genvar i = 0; i < 4; ++i) begin : bank
    localparam int VALUE = i;
  end
  mid m ();
  // If the nested forward connection cannot be resolved, do not use the default index.
  initial $display("%d", bank[m.u.IDX].VALUE);
endmodule
