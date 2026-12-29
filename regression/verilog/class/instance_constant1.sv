module main;
  class a_cls;
    const int c;
    // 1800-2017 8.19: instance constants are assigned in the constructor
    function new(int val);
      c = 20 * val;
    endfunction
  endclass
  p1: assert final (1);
endmodule
