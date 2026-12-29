// a target scope is a module or an interface (23.11), not a user-defined
// primitive
primitive inv (output y, input a); table 0 : 1; 1 : 0; endtable endprimitive
module chk; endmodule
module top; wire y, a; inv g (y, a); endmodule
bind inv chk c ();
