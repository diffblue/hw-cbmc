// Instance constants assigned in the constructor (8.19), constant
// concatenations in class parameters, and type parameter lists (6.20.3)
package pk;
  class Box #(parameter W = 1);
    logic [W-1:0] v;
  endclass
  localparam int arr[3] = '{1, 2, 3};
endpackage

function int f(int a);
  return a;
endfunction

class Holder;
  const int c;
  const int g = 12;
  localparam Max_int = {$bits(int) - 1{1'b1}};
  localparam [7:0] Cat = {4'h3, 4'h5};
  localparam M = f(2) + 1;
  localparam type T1 = int, T2 = pk::Box #(4);
  T2 b;
  function new(int val);
    c = 20 * val;
  endfunction
endclass

module class_consts;
  Holder h;
  int x;
  initial begin
    h = new(3);
    x = h.c + h.g;
  end
  // a parameterized class of a package as a variable type (8.25)
  pk::Box #(8) b8;
  localparam int K = Holder::Max_int;
  localparam logic [7:0] C2 = Holder::Cat;
endmodule
