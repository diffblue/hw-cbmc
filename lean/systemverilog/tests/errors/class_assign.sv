class animal; endclass
class dog extends animal; endclass
module m;
  animal a;
  dog d;
  initial begin
    a = new;
    d = a;
  end
endmodule
