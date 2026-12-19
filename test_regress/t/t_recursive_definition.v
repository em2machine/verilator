// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

module t;
  class uvm_built_in_comp #(
      type T = int
  );
    static function int width();
      return $bits(T);
    endfunction
  endclass

  class uvm_in_order_comparator #(
      type T = int,
      type comp_type = uvm_built_in_comp#(T)
  );
    static int count;
    function int width();
      return comp_type::width();
    endfunction
  endclass

  class uvm_in_order_built_in_comparator #(
      type T = int
  ) extends uvm_in_order_comparator #(T);
  endclass

  class sized_comparator #(
      int N = 4,
      type comp_type = uvm_built_in_comp#(bit [N-1:0])
  );
    static function int width();
      return comp_type::width();
    endfunction
  endclass

  typedef uvm_in_order_comparator#(bit [7:0]) implicit_t;
  typedef uvm_in_order_comparator#(
      .comp_type(uvm_built_in_comp#(bit [7:0])),
      .T(bit [7:0])
  ) explicit_t;

  initial begin
    automatic uvm_in_order_built_in_comparator #(int) sb = new;
    automatic uvm_in_order_built_in_comparator #(bit [7:0]) narrow = new;
    automatic uvm_in_order_comparator #(.T()) empty_override = new;
    if (empty_override.width() != 32) $stop;
    if (sized_comparator#(11)::width() != 11) $stop;
    if (sb.width() != 32 || narrow.width() != 8) $stop;
    implicit_t::count = 42;
    if (explicit_t::count != 42) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
