// --show-parse of tasks and functions (13) and DPI (35); checked by
// tests/run.sh against subroutines.expected
module subroutines;
  // 13.3, 13.5: all argument directions, defaults (13.5.3), an argument
  // without a type that inherits the previous one (13.5)
  task automatic t(input int a, output logic [3:0] b, inout byte c,
                   ref int d, input int e = 5, f = 6);
    int tmp;
    tmp = a + e + f;
    b = tmp[3:0];
    c = c + 1;
    d = tmp;
  endtask
  // 13.4: implicit return type with a range
  function automatic [7:0] g(ref int x, input bit y = 1'b0);
    return x[7:0] ^ {8{y}};
  endfunction
  // 13.4.1: void function, static lifetime
  function static void h();
  endfunction
  // 35.5.4 import declarations, 35.5.2 pure and context, a c_identifier
  import "DPI-C" pure function int c_add(input int a, input int b);
  import "DPI-C" context task c_task(output int r, inout bit [7:0] v);
  import "DPI-C" c_name = function void c_void();
  // 35.5.3 export declarations
  export "DPI-C" function g2;
  export "DPI-C" e_name = task t2;
  function int g2(int a);
    return a;
  endfunction
  task t2;
  endtask
  int i, k;
  logic [3:0] o;
  byte bb;
  initial begin
    t(1, o, bb, i);
    t(.a(1), .b(o), .c(bb), .d(i), .e(), .f(2));
    k = g(i);
    h();
  end
endmodule
