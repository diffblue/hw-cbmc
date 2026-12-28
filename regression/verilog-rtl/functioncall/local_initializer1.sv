module main(input [3:0] a);

  // The variables of an automatic function are automatic, and are initialized
  // each time the function is called (1800-2017 6.21, 13.4.2).
  function automatic [3:0] f(input [3:0] x);
    logic [3:0] t = 3;
    t = t + x;
    f = t;
  endfunction

  p0: assert final (f(a) == 4'(a + 3));

  // the initializer reads an argument
  function automatic [3:0] g(input [3:0] x);
    logic [3:0] t = x + 1;
    g = t;
  endfunction

  p1: assert final (g(a) == 4'(a + 1));

  // a block in an automatic function
  function automatic [3:0] h(input [3:0] x);
    begin
      logic [3:0] t = x + 2;
      h = t;
    end
  endfunction

  p2: assert final (h(a) == 4'(a + 2));

  // with the keyword automatic in the declaration
  function automatic [3:0] k(input [3:0] x);
    automatic logic [3:0] t = x + 3;
    k = t;
  endfunction

  p3: assert final (k(a) == 4'(a + 3));

  // an automatic task
  task automatic inc(input [3:0] x, output [3:0] y);
    logic [3:0] t = x + 1;
    y = t;
  endtask

  logic [3:0] r;
  always_comb inc(a, r);
  p4: assert final (r == 4'(a + 1));

  p5: assert final (f(a) == a);

endmodule
