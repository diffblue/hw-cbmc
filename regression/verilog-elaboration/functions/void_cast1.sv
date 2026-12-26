// 1800-2017 13.4.1: the return value of a function may be discarded
// by casting the function call to void
module main;

  int count;

  function int bump(input int delta);
    count = count + delta;
    return count;
  endfunction

  initial begin
    count = 1;
    void'(bump(2));
    assert(count == 3);
    void'(bump(4));
    assert(count == 7);
    void'($clog2(8));
  end

endmodule
