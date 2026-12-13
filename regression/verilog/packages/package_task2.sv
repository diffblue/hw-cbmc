package moo;

  int data;

  task foo;
    data = 123;
  endtask

endpackage

module main;
  import moo::*;

  initial begin
    foo();
    assert(moo::data == 123);
  end

endmodule
