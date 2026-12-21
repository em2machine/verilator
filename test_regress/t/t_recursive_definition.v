// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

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

  class narrow_default #(
      type C = uvm_built_in_comp#(bit [7:0])
  );
    static int count;
    static function int width();
      return C::width();
    endfunction
  endclass

  class bare_default #(
      type C = uvm_built_in_comp
  );
    static int count;
  endclass

  typedef uvm_built_in_comp#(int) int_comp_t;
  typedef bare_default#(int_comp_t) via_typedef_t;
  typedef narrow_default#(.C(int_comp_t)) wide_t;
  typedef narrow_default#() narrow_t;
  typedef uvm_in_order_comparator#(bit [7:0], int_comp_t) override_t;
  typedef uvm_in_order_comparator#(bit [7:0]) implicit_t;
  typedef uvm_in_order_comparator#(
      .comp_type(uvm_built_in_comp#(bit [7:0])),
      .T(bit [7:0])
  ) explicit_t;

  initial begin
    automatic uvm_in_order_built_in_comparator #(int) sb = new;
    automatic uvm_in_order_built_in_comparator #(bit [7:0]) narrow = new;
    automatic uvm_in_order_comparator #(.T()) empty_override = new;
    automatic override_t overridden = new;
    `checkd(empty_override.width(), 32);
    `checkd(sized_comparator#(11)::width(), 11);
    `checkd(sb.width(), 32);
    `checkd(narrow.width(), 8);
    `checkd(overridden.width(), 32);
    override_t::count = 5;
    implicit_t::count = 42;
    `checkd(explicit_t::count, 42);
    `checkd(override_t::count, 5);
    `checkd(wide_t::width(), 32);
    `checkd(narrow_t::width(), 8);
    wide_t::count = 7;
    narrow_t::count = 9;
    `checkd(wide_t::count, 7);
    // A bare default and an explicit alias of its default specialization share storage.
    via_typedef_t::count = 13;
    `checkd(bare_default#()::count, 13);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
