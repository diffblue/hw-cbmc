-- IEEE 1076-1993 3.2.1: the element subtype of an array type definition
-- must be a constrained subtype; an array element cannot be an
-- unconstrained array. (IEEE 1076-2008 5.3.2.1 allows unconstrained
-- element subtypes.) VESTs tc396.
entity array_element_unconstrained is
end;
architecture rtl of array_element_unconstrained is
  type a1 is array (natural range <>) of bit;
  type a2 is array (0 to 1) of a1; -- illegal in VHDL-93: element unconstrained
begin
end;
