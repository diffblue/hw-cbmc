// Tagged patterns (12.6) on values with x and z bits: a tag with x or z
// bits, or one that is not the index of a member, matches no member, also in
// casez and casex, where the x and z bits of constants are wildcards (12.6.1).
module top;
  typedef union tagged packed {
    logic [3:0] A;
    logic [3:0] B;
    bit [3:0] C;
  } P;
  typedef union tagged {
    struct { logic [3:0] v1, v2; } a;
    struct { logic [7:0] v1, v2; } b;
  } U;
  typedef struct packed { bit b; logic l; } S;
  typedef union tagged packed { S s; logic [1:0] l; } PS;
  P p;
  U u;
  PS ps;

  task automatic show(P p);
    string s;
    case (p) matches
      tagged A .v: s = $sformatf("A %b", v);
      tagged B .v: s = $sformatf("B %b", v);
      // bit: x and z are 0
      tagged C .v: s = $sformatf("C %b", v);
      default: s = "none";
    endcase
    casez (p) matches
      tagged A 4'b1??0: s = {s, ", A 1??0"};
      tagged A .*: s = {s, ", A"};
      tagged B .*: s = {s, ", B"};
      tagged C 4'b0?00: s = {s, ", C 0?00"};
      tagged C .*: s = {s, ", C"};
      default: s = {s, ", none"};
    endcase
    casex (p) matches
      tagged A 4'b1xx0: s = {s, ", A 1xx0"};
      tagged A .*: s = {s, ", A"};
      tagged B .*: s = {s, ", B"};
      tagged C .*: s = {s, ", C"};
      default: s = {s, ", none"};
    endcase
    $display("%b: %s", p, s);
  endtask

  initial begin
    show(p);
    p = 6'b001010; show(p);
    p = 6'b001x00; show(p);
    p = 6'b00xxxx; show(p);
    p = 6'b01x1z0; show(p);
    p = 6'b10x1z0; show(p);
    p = 6'b110000; show(p);
    p = 6'b0x1010; show(p);
    p = 6'bz01010; show(p);

    // the members of a packed structure also have their own type
    ps = 3'b0xx;
    if (ps matches tagged s '{.b, .l}) $display("struct %b %b", b, l);

    casex (u) matches
      tagged a .*: $display("wrong");
      tagged b .*: $display("wrong");
      default: $display("unset");
    endcase
    u = tagged a '{4'b01zx, 4'd9};
    if (u matches tagged a '{4'b01zx, .v}) $display("if a %0d", v);
    if (u matches tagged a '{4'b010x, .v}) $display("wrong");
    casez (u) matches
      tagged a '{4'b0100, .*}: $display("wrong");
      tagged a '{4'b010x, .v}: $display("casez a %0d", v);
    endcase
    casex (u) matches
      tagged b '{.*, .*}: $display("wrong");
      tagged a '{4'b0110, .v}: $display("casex a %0d", v);
    endcase
    u = tagged b '{8'hff, 8'd200};
    casex (u) matches
      tagged a '{4'bxxxx, .*}: $display("wrong");
      tagged b '{8'b1xxxxxxx, .v}: $display("casex b %0d", v);
    endcase
  end
endmodule
