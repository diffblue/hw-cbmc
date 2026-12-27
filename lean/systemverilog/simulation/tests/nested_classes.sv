// nested classes (8.23) and constraint blocks (18.5) in a design that
// does not construct objects: the class types are usable
class Outer;
  typedef bit [3:0] word_t;
  class Inner;
    typedef word_t [1:0] pair_t;
    rand word_t w;
    rand int unsigned n;
    constraint c { w inside {[1:8]}; soft w != 3; n dist {1 := 2, [2:4] :/ 1}; }
  endclass
endclass

module top;
  Outer::word_t a;
  Outer::Inner::pair_t p;
  initial begin
    a = 4'b1010;
    p = {a, 4'b0011};
    #1 $display("a=%b p=%h bits=%0d", a, p, $bits(p));
  end
endmodule
