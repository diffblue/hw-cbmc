// A covergroup is visible in the scope that declares it (19.3, 3.13): a
// class of the name of a covergroup of another module is that class, and
// 'new' constructs an object of the class.
module a;
  bit v;
  covergroup tracker; coverpoint v; endgroup
endmodule

module b;
  class tracker;
    function void start(); $display("started"); endfunction
  endclass
  initial begin
    tracker t = new;
    t.start();
    $display("done");
  end
endmodule

module top;
  a i_a();
  b i_b();
endmodule
